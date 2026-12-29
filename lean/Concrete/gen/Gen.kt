// Generator of the Lean data: a system of automata, its product built by our program, and the set of reachable
// pairs (states of the system, states of the product) - the certificate for the checker in Check.lean.
//
//   lean  <dir> <system>...          write <dir>/<Name>.lean for every system
//   words <dir> <count> <system>...  write <dir>/<Name>.words: random words and the outputs of the Kotlin simulator
//
// <system> is a file of benchmark/systems, or "pcdk" (P[C,D], D[K]), or "pcdk_wrong" (the same system, multiplied
// in the wrong order P, D, C, K), or "random:<seed>" (a random system, only to compare the Lean and Kotlin
// simulators: it has no product, its first automaton alone stands in the place of the product).

import java.io.File
import kotlin.random.Random

private fun Automaton.key() = id.first()

// ---- systems ----

private fun two(id: String, parent: String, nested: List<String>, x: String, out: String) =
    AutomatonBuilder(id, listOf(id)).automationEvent("e", parent).environmentEvent(out)
        .environmentEvent(x).environmentEvent("!$x")
        .state(0, "a", nestedFsmIds = nested).state(1, "b", nestedFsmIds = nested)
        .transition(0, 1, "e", listOf(x), listOf(out)).transition(1, 0, "e", listOf(x), listOf(out)).build()

// The system of the test "automata nested in a later sibling are multiplied before the earlier sibling".
private fun pcdk() = listOf(
    AutomatonBuilder("P", listOf("P")).environmentEvent("e").environmentEvent("zP")
        .state(0, "s0", nestedFsmIds = listOf("C", "D")).transition(0, 0, "e", listOf(), listOf("zP")).build(),
    two("C", "P", listOf(), "x1", "zC"), two("D", "P", listOf("K"), "x2", "zD"), two("K", "D", listOf(), "x3", "zK"),
)

// Four automata with arbitrary nesting (also cyclic and in several places), addressed events, "*", entry actions,
// guards on conditions and on states, and literals that are not declared.
private fun randomSystem(seed: Int): List<Automaton> {
    val r = Random(seed)
    val ids = listOf("A", "B", "C", "D")
    fun some(l: List<String>, p: Double) = l.filter { r.nextDouble() < p }.shuffled(r)
    val rank = ids.shuffled(r) // events are mostly addressed to automata with a greater rank
    return ids.map { id ->
        val b = AutomatonBuilder(id, listOf(id))
        val others = ids - id
        val external = listOf("e1", "e2", "e3")
        for (e in external) if (id == "A" || r.nextInt(4) == 0) b.environmentEvent(e) else b.automationEvent(e, others.random(r))
        b.automationEvent("*", others.random(r))
        val sends = listOf("m1", "m2", "m3")
        for (m in sends) {
            val to = others.filter { rank.indexOf(it) > rank.indexOf(id) || r.nextInt(6) == 0 } + "Z"
            b.automationEvent(m, to.random(r))
        }
        val z = listOf("z$id", "y$id").onEach { b.environmentEvent(it) }
        val lits = listOf("x1", "!x1", "x2", "!x2").onEach { b.environmentEvent(it) } + listOf("undeclared") +
            (0..3).map { i -> "s$i".also { b.automationStateEvent(it, (others + "Z").random(r), null, r.nextInt(3), r.nextBoolean()) } }
        for (s in 0..2) b.state(s, "s$s", some(z + sends, 0.15), some(others + "Z", 0.35))
        repeat(10) {
            b.transition(r.nextInt(3), r.nextInt(3), (external + sends + "*").random(r), some(lits, 0.15), some(z + sends, 0.35))
        }
        b.build()
    }
}

class Case(val name: String, val system: List<Automaton>, val order: List<String>, val product: Automaton)

private fun load(arg: String): Case {
    if (arg.startsWith("random:")) {
        val system = randomSystem(arg.removePrefix("random:").toInt())
        return Case("Random" + arg.removePrefix("random:"), system, listOf(), system[0])
    }
    val (name, system) = when (arg) {
        "pcdk" -> "Pcdk" to pcdk()
        "pcdk_wrong" -> "PcdkWrong" to pcdk()
        else -> {
            val f = File(arg)
            f.nameWithoutExtension.removePrefix("unimod__").split("_", "-").filter { it.isNotEmpty() }
                .joinToString("") { it.replaceFirstChar(Char::uppercase) } to systemFromJson(f.readText()).automata
        }
    }
    val prepared = prepareForProduct(system)
    val byId = prepared.associateBy { it.key() }
    val order = if (arg == "pcdk_wrong") listOf("P", "D", "C", "K")
        else chooseOrder(prepared, orderConstraints(prepared)) ?: error("$arg: no order")
    val product = multiplyChain(byId.getValue(order[0]), *order.drop(1).map { byId.getValue(it) }.toTypedArray())
    return Case(name, system, order, product)
}

// ---- numbers instead of names ----

class Names(system: List<Automaton>, product: Automaton) {
    val base = LinkedHashMap<String, Int>() // name without "!" -> k >= 1
    val automata = system.withIndex().associate { (i, a) -> a.key() to i }

    init {
        for (a in system + product) {
            a.events.forEach { add(it.id) }
            a.transitions.forEach { t -> add(t.eventId); t.inputIds.forEach(::add); t.enterEventsId.forEach(::add) }
        }
        require(system.all { it.id.size == 1 } && automata.size == system.size)
    }

    private fun add(id: String) {
        val b = id.removePrefix("!")
        require(!b.startsWith("!"))
        if (b != "*") base.getOrPut(b) { base.size + 1 }
    }

    fun num(id: String): Int {
        if (id == "*") return 0
        val k = base.getValue(id.removePrefix("!"))
        return if (id.startsWith("!")) 2 * k + 1 else 2 * k
    }

    // an automaton outside the system gets a number that no automaton has
    private val foreign = HashMap<String, Int>()
    fun automaton(id: String) = automata[id] ?: foreign.getOrPut(id) { automata.size + foreign.size }
}

private fun kind(n: Names, e: EventInput): String = when (e) {
    is EnvironmentEventInput -> ".env"
    is AutomationEventInput -> {
        require(e.nestedEventId == null) { "an unfinished delivery in the product: $e" }
        ".auto ${n.automaton(e.automationId)}"
    }
    is AutomationStateEventInput -> ".state ${n.automaton(e.automationId)} ${e.stateId} ${e.eq}"
}

private fun automatonToLean(n: Names, def: String, a: Automaton): String {
    fun nums(ids: List<String>) = ids.joinToString(", ", "[", "]") { n.num(it).toString() }
    val b = StringBuilder()
    fun comment(s: String) = s.replace("-/", "- /").replace("\n", " ")
    // The product may declare one id several times with different descriptions; the kinds must agree.
    val events = a.events.map { n.num(it.id) to kind(n, it) }.distinct()
    require(events.map { it.first }.distinct().size == events.size) { "$def: one id is declared in different ways" }
    fun state(s: State) =
        "⟨${s.id}, ${nums(s.enterEventsId)}, ${s.nestedFsmIds.map { n.automaton(it) }}, [" +
            a.getTransitionFromState(s.id).joinToString(",") { t ->
                "\n      ⟨${n.num(t.eventId)}, ${nums(t.inputIds)}, ${nums(t.enterEventsId)}, ${t.toStateId}⟩"
            } + "]⟩"
    // A large automaton: every state is a separate definition (one big term is slow to elaborate).
    val large = a.states.size > 20
    if (large) for (s in a.states) b.append("/-- ${comment(s.name)} -/\ndef ${def}_s${s.id} : State :=\n    ${state(s)}\n\n")
    b.append("/-- ${comment(a.name)} (${a.id.joinToString(", ")}) -/\n")
    b.append("def $def : Automaton where\n")
    b.append("  ids := ${a.id.map { n.automaton(it) }}\n  start := ${a.startStateId}\n")
    b.append("  events := [")
    b.append(events.chunked(8).joinToString(",\n    ") { l -> l.joinToString(", ") { (e, k) -> "($e, $k)" } })
    b.append("]\n  states := [")
    b.append(if (large) a.states.chunked(8).joinToString(",\n    ") { l -> l.joinToString(", ") { "${def}_s${it.id}" } }
        else a.states.joinToString(",") { "\n    -- ${comment(it.name)}\n    ${state(it)}" })
    b.append("]\n")
    return b.toString()
}

// ---- reachable pairs ----

/** Answers from `known`; a condition that was not known gets `true` and is remembered in `asked`. */
private class Asked(val known: Map<String, Boolean>) : AbstractMap<String, Boolean>() {
    val asked = LinkedHashMap(known)
    override val entries get() = asked.entries
    override fun get(key: String): Boolean = asked.getOrPut(key) { true }
}

private class Exploration(val pairs: List<Pair<List<Int>, List<Int>>>, val mismatch: List<Pair<String, Map<String, Boolean>>>?)

/** All pairs reachable by the events, for all values of the conditions that a step reads. */
private fun explore(c: Case, events: List<String>): Exploration {
    val sys = StateAutomatons(c.system)
    val prod = StateAutomatons(listOf(c.product))
    data class P(val s: Map<String, Int>, val p: Map<String, Int>)
    fun P.vector() = c.system.map { s.getValue(it.key()) } to p.values.toList()
    val start = P(sys.snapshot(), prod.snapshot())
    val from = LinkedHashMap<P, Pair<P, Pair<String, Map<String, Boolean>>>?>()
    from[start] = null
    fun history(p: P): List<Pair<String, Map<String, Boolean>>> =
        generateSequence(from[p]) { from[it.first] }.map { it.second }.toList().reversed()
    val queue = ArrayDeque(listOf(start))
    while (queue.isNotEmpty()) {
        val x = queue.removeFirst()
        for (e in events) {
            val todo = ArrayDeque(listOf(mapOf<String, Boolean>()))
            while (todo.isNotEmpty()) {
                val known = todo.removeLast()
                val cond = Asked(known)
                sys.restore(x.s); prod.restore(x.p)
                sys.conditions = cond; prod.conditions = cond
                val o1 = sys.execute(e).map { it.id }
                val o2 = prod.execute(e).map { it.id }
                val letter = e to cond.asked.toMap()
                if (o1 != o2) return Exploration(listOf(), history(x) + letter)
                val y = P(sys.snapshot(), prod.snapshot())
                if (y !in from) { from[y] = x to letter; queue.add(y) }
                // other branches: the answers up to a new question, then `false`
                val answers = cond.asked.entries.map { it.key to it.value }
                for (i in known.size until answers.size)
                    todo += (answers.take(i) + (answers[i].first to false)).toMap()
            }
        }
    }
    return Exploration(from.keys.map { it.vector() }, null)
}

private fun envEvents(c: Case) = (c.system + c.product).flatMap { a ->
    a.events.filterIsInstance<EnvironmentEventInput>().map { it.id } }.distinct()

private fun triggers(c: Case) = c.system.flatMap { a -> a.transitions.map { it.eventId } }.toSet()

// ---- output ----

private fun writeLean(dir: File, c: Case) {
    val n = Names(c.system, c.product)
    val all = envEvents(c)
    var events = all
    var x = if (c.order.isEmpty()) Exploration(listOf(), null) else explore(c, all)
    // Events that trigger no transition: a nested automaton that declares an output is "the first automaton that
    // declares the event"; with "*" transitions it would react on its own (see checkEquivalence).
    val restricted = x.mismatch != null && c.name != "PcdkWrong"
    if (restricted) {
        println("${c.name}: outputs differ if an output or a condition is sent as an event: ${x.mismatch}")
        events = all.filter { it in triggers(c) }
        x = explore(c, events)
    }
    val b = StringBuilder()
    b.append("import Concrete.Semantics\n/-!\n# ${c.name}: the system and its product\n\n")
    b.append("Generated by `gen/Gen.kt`, do not edit.  The product is built by the program in the order\n")
    b.append("${c.order.joinToString(", ")}: ${c.product.states.size} states, ${c.product.transitions.size} transitions.\n\n")
    b.append("Automata: ${n.automata.entries.joinToString(", ") { "${it.value} = ${it.key}" }}\n\n")
    b.append("Names (`2*k`; the number `2*k+1` is the negation `!name`):\n")
    val about = (c.system.flatMap { it.events }).filter { !it.description.isNullOrBlank() }
        .groupBy { it.id }.mapValues { it.value.first().description }
    for ((name, k) in n.base) b.append("  ${2 * k} = $name${about[name]?.let { " - " + it.replace("\n", " ") } ?: ""}\n")
    b.append("-/\n\nnamespace Concrete.${c.name}\n\n")
    c.system.forEachIndexed { i, a -> b.append(automatonToLean(n, "a$i", a)).append("\n") }
    b.append("/-- The original system. -/\ndef sys : System := ${c.system.indices.map { "a$it" }}\n\n")
    b.append(automatonToLean(n, "product", c.product)).append("\n")
    b.append("/-- The product as a system of one automaton. -/\ndef prod : System := [product]\n\n")
    b.append(if (restricted) "/-- External events: environment events that trigger some transition of the system. -/\n"
        else "/-- All ids declared as environment events. -/\n")
    b.append("def events : List Nat := ${events.map { n.num(it) }}\n\n")
    val mismatch = x.mismatch
    if (mismatch == null) {
        b.append("/-- Reachable pairs (states of the system, state of the product). -/\n")
        b.append("def pairs : List (List Nat × List Nat) := [\n")
        b.append(x.pairs.joinToString(",\n") { (s, p) -> "  ($s, $p)" }).append("]\n\n")
    } else {
        b.append("/-- A word on which the outputs differ: events and the conditions that are true. -/\n")
        b.append("def badWord : List (Nat × List Nat) := [")
        b.append(mismatch.joinToString(", ") { (e, v) -> "(${n.num(e)}, ${v.filterValues { it }.keys.map { n.num(it) / 2 }})" })
        b.append("]\n\n")
    }
    b.append("end Concrete.${c.name}\n")
    File(dir, "${c.name}.lean").writeText(b.toString())
    println("${c.name}: ${c.system.size} automata, product ${c.product.states.size} / ${c.product.transitions.size}, " +
        "${x.pairs.size} pairs, ${events.size} of ${all.size} events" + (mismatch?.let { ", MISMATCH $it" } ?: ""))
}

// One word per line: letters "event:conditions that are true" | outputs of the system | outputs of the product,
// steps are separated by ";", numbers by ",".
private fun writeWords(dir: File, c: Case, count: Int) {
    val n = Names(c.system, c.product)
    val all = envEvents(c)
    val main = all.filter { it in triggers(c) }
    val conditions = n.base.keys.toList()
    val random = Random(7)
    val sys = StateAutomatons(c.system)
    val prod = StateAutomatons(listOf(c.product))
    val b = StringBuilder()
    fun nums(l: List<Int>) = l.joinToString(",")
    repeat(count) {
        sys.reset(); prod.reset()
        val letters = ArrayList<String>(); val o1 = ArrayList<String>(); val o2 = ArrayList<String>()
        repeat(1 + random.nextInt(60)) {
            val e = if (random.nextInt(10) == 0) all.random(random) else main.random(random)
            val v = conditions.associateWith { random.nextInt(3) > 0 }
            sys.conditions = v; prod.conditions = v
            letters += "${n.num(e)}:" + nums(v.filterValues { it }.keys.map { n.num(it) / 2 })
            o1 += nums(sys.execute(e).map { n.num(it.id) })
            o2 += nums(prod.execute(e).map { n.num(it.id) })
        }
        b.append(letters.joinToString(";")).append("|").append(o1.joinToString(";")).append("|")
            .append(o2.joinToString(";")).append("\n")
    }
    File(dir, "${c.name}.words").writeText(b.toString())
}

fun main(args: Array<String>) {
    val dir = File(args[1]).apply { mkdirs() }
    when (args[0]) {
        "lean" -> args.drop(2).forEach { writeLean(dir, load(it)) }
        "words" -> args.drop(3).forEach {
            try { writeWords(dir, load(it), args[2].toInt()) } catch (e: Throwable) { println("$it: ${e.javaClass.simpleName}") }
        }
    }
}
