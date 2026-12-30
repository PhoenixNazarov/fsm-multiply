import java.io.File

// Looks for places in a system that are worth the developer's attention, using the reachable product:
//   1. memory of sleeping automata: a nested automaton keeps a state other than the start one while its parent is
//      outside the state of nesting. The memory is HARMLESS if it never changes the behaviour (the minimal automaton
//      forgets it) and OBSERVABLE otherwise; for an observable one a shortest input sequence that shows the
//      difference is printed;
//   2. sizes: reachable combinations P, the same without the memory of sleeping automata K, states of the minimal
//      automaton M, and the size H a system without such memory cannot exceed (sum over the states of a parent of
//      the products over the automata nested in the state);
//   3. transitions of the original automata that never fire and states that are never entered;
//   4. combinations that cannot be left.
// All conditions are taken as independent inputs, so "never fires" is exact and "fires" may be optimistic.
//   java -cp <jar> FindingsKt system.json [root of a part]

class Findings(private val system: List<Automaton>, private val members: List<String> = system.map { it.id.first() },
               maxStates: Int = 50_000, private val maxCases: Long = 4_000_000) {
    private class Step(val cond: Map<String, Boolean>, val to: Int, val out: List<String>)
    class Memory(val automaton: String, val groups: Int, val observable: Boolean, val witness: String?)

    private val byId = system.associateBy { it.id.first() }
    private val ix = members.withIndex().associate { (i, m) -> m to i }
    private val starts = members.map { byId.getValue(it).startStateId }
    private val nestedSomewhere = members.flatMap { m -> byId.getValue(m).states.flatMap { it.nestedFsmIds } }.toSet()

    val states: List<List<Int>>
    private val steps: List<Map<String, List<Step>>>
    private val parent = HashMap<Int, Pair<Int, String>>()
    private val firedIds = HashSet<java.util.UUID>()
    private val entered = HashSet<Pair<String, Int>>()
    var cases = 0L; private set
    /** false if the walk was cut: then only the sizes P and K are known. */
    val complete: Boolean

    init {
        val idOf = HashMap<List<Int>, Int>()
        val raw = ArrayList<HashMap<String, MutableList<Triple<Map<String, Boolean>, List<Int>, List<String>>>>>()
        fun id(c: List<Int>) = idOf.getOrPut(c) { raw += HashMap(); idOf.size }
        val walker = ReachableProduct(system, members)
        id(walker.start)
        var ok = true
        val all = walker.walk(maxStates) { c ->
            cases++
            c.fired.forEach { firedIds += it.second.uuid; entered += it.first to it.second.toStateId }
            if (cases > maxCases) { ok = false; return@walk }
            raw[id(c.from)].getOrPut(c.event) { ArrayList() } += Triple(c.conditions, c.to, c.outputs.map { it.id })
        }
        complete = ok
        states = all.toList().also { it.forEach(::id) }.sortedBy { idOf.getValue(it) }
        steps = raw.map { m -> m.mapValues { (_, l) -> l.map { Step(it.first, idOf.getValue(it.second), it.third) } } }
        if (complete) {
            val seen = hashSetOf(0); val queue = ArrayDeque(listOf(0))
            while (queue.isNotEmpty()) { val s = queue.removeFirst()
                for ((e, l) in steps[s]) for (st in l) if (seen.add(st.to)) { parent[st.to] = s to label(e, st.cond); queue += st.to } }
        }
    }

    private fun label(event: String, cond: Map<String, Boolean>) =
        event + cond.filterValues { it }.keys.sorted().let { if (it.isEmpty()) "" else " (${it.joinToString()})" }

    private fun active(c: List<Int>): Set<String> {
        val res = members.filter { it !in nestedSomewhere }.toMutableSet()
        val queue = ArrayDeque(res)
        while (queue.isNotEmpty()) {
            val m = queue.removeFirst()
            byId.getValue(m).getState(c[ix.getValue(m)]).nestedFsmIds.forEach { if (it in ix && res.add(it)) queue += it }
        }
        return res
    }

    /** P: reachable combinations of states. */
    val reachable get() = states.size

    /** K: the same when every sleeping automaton is put to its start state. */
    val withoutMemory by lazy { states.map { c -> val a = active(c); c.mapIndexed { i, q -> if (members[i] in a) q else starts[i] } }.toSet().size }

    /** The product of the numbers of states. */
    val upperBound get() = members.fold(1.0) { p, m -> p * byId.getValue(m).states.size }

    /** H: the number of combinations in which every sleeping automaton is in its start state (a bound for K). */
    val hierarchyBound: Double by lazy {
        val memo = HashMap<String, Double>()
        fun count(m: String): Double = memo.getOrPut(m) {
            byId.getValue(m).states.sumOf { s -> s.nestedFsmIds.distinct().filter { it in ix }.fold(1.0) { p, n -> p * count(n) } }
        }
        members.filter { it !in nestedSomewhere }.fold(1.0) { p, m -> p * count(m) }
    }

    // ---- minimal automaton: the coarsest partition in which states of one block answer alike to every input ----

    private val events by lazy { steps.flatMap { it.keys }.toSortedSet().toList() }

    /** Block of every state in the minimal automaton. */
    val block: IntArray by lazy {
        check(complete)
        var cur = IntArray(states.size); var count = 1
        val outIds = HashMap<List<String>, Int>()
        while (true) {
            val nodes = HashMap<Any, Int>()
            fun tree(live: List<Step>, assigned: Map<String, Boolean>): Int {
                val leaves = live.map { outIds.getOrPut(it.out) { outIds.size } to cur[it.to] }.distinct()
                if (leaves.size == 1) return nodes.getOrPut(leaves[0]) { nodes.size }
                val v = live.flatMap { it.cond.keys }.filter { it !in assigned }.minOrNull() ?: error("guards overlap")
                val lo = tree(live.filter { it.cond[v] != true }, assigned + (v to false))
                val hi = tree(live.filter { it.cond[v] != false }, assigned + (v to true))
                return if (lo == hi) lo else nodes.getOrPut(Triple(v, lo, hi)) { nodes.size }
            }
            val sig = HashMap<List<Int>, Int>()
            val next = IntArray(states.size) { s ->
                sig.getOrPut(listOf(cur[s]) + events.map { e -> steps[s][e]?.let { tree(it, mapOf()) } ?: -1 }) { sig.size }
            }
            if (sig.size == count) break
            cur = next; count = sig.size
        }
        cur
    }

    /** M: states of the minimal automaton. */
    val minimal get() = block.toSet().size

    // ---- memory of sleeping automata ----

    private fun compatible(a: Map<String, Boolean>, b: Map<String, Boolean>): Boolean {
        if (a.any { (k, v) -> b[k]?.let { it != v } == true }) return false
        // two different states of one automaton outside of the part cannot hold together
        val t = (a.filterValues { it }.keys + b.filterValues { it }.keys).filter { "=" in it }
        return t.map { it.substringBefore("=") }.let { it.size == it.toSet().size }
    }

    /** A shortest input sequence after which the states [s] and [t] answer differently. */
    private fun distinguish(s: Int, t: Int, limit: Int = 200_000): String? {
        val from = HashMap<Pair<Int, Int>, Pair<Pair<Int, Int>, String>>()
        val start = s to t
        val seen = hashSetOf(start); val queue = ArrayDeque(listOf(start))
        fun word(p: Pair<Int, Int>): List<String> { val res = ArrayDeque<String>(); var c = p
            while (c != start) { val (prev, l) = from.getValue(c); res.addFirst(l); c = prev }; return res }
        while (queue.isNotEmpty() && seen.size < limit) {
            val p = queue.removeFirst()
            for (e in events) for (x in steps[p.first][e].orEmpty()) for (y in steps[p.second][e].orEmpty()) {
                if (!compatible(x.cond, y.cond)) continue
                val l = label(e, x.cond + y.cond)
                if (x.out != y.out) return (word(p) + l).joinToString("; ") + " ⇒ выходы [${x.out.joinToString()}] и [${y.out.joinToString()}]"
                val n = x.to to y.to
                if (x.to != y.to && seen.add(n)) { from[n] = p to l; queue += n }
            }
        }
        return null
    }

    private fun pathTo(s: Int): String { val res = ArrayDeque<String>(); var c = s
        while (true) { val (p, l) = parent[c] ?: break; res.addFirst(l); c = p }; return res.joinToString("; ").ifEmpty { "—" } }

    private fun name(m: String, q: Int) = "$q «${byId.getValue(m).getState(q).name}»"

    /** For every automaton that sleeps in different states: is the difference ever seen in the behaviour. */
    val memory: List<Memory> by lazy {
        check(complete)
        members.filter { it in nestedSomewhere }.mapNotNull { m ->
            val i = ix.getValue(m)
            // combinations that differ only in the state of m while m sleeps
            val groups = states.indices.filter { m !in active(states[it]) }
                .groupBy { s -> states[s].filterIndexed { k, _ -> k != i } }.values.filter { it.size > 1 }
            if (groups.isEmpty()) return@mapNotNull null
            var best: String? = null; var tried = 0
            for (g in groups) {
                if (g.map { block[it] }.toSet().size == 1 || tried >= 12) continue
                val base = g.firstOrNull { states[it][i] == starts[i] } ?: g[0]
                val other = g.first { block[it] != block[base] }
                tried++
                val w = distinguish(base, other) ?: continue
                val text = "${m} спит в ${name(m, states[other][i])} вместо ${name(m, states[base][i])}; остальные автоматы: " +
                    members.indices.filter { it != i }.joinToString(", ") { "${members[it]}=${states[base][it]}" } +
                    ".\n         Как попасть: ${pathTo(other)}.\n         Различие: $w"
                if (best == null || text.length < best.length) best = text
            }
            Memory(m, groups.size, best != null, best)
        }
    }

    // ---- transitions that never fire, states never entered, combinations that cannot be left ----

    val deadTransitions: List<Pair<String, Transition>> by lazy {
        members.flatMap { m -> byId.getValue(m).transitions.filter { it.uuid !in firedIds }.map { m to it } }
    }
    val deadStates: List<Pair<String, Int>> by lazy {
        members.flatMapIndexed { i, m ->
            byId.getValue(m).states.map { it.id }.filter { it != starts[i] && (m to it) !in entered }.map { m to it } }
    }
    val traps: List<Int> by lazy { states.indices.filter { s -> steps[s].values.all { l -> l.all { it.to == s } } } }

    fun stat(name: String): String {
        val mem = if (complete) memory else listOf()
        fun n(d: Double) = if (d < 1e15) d.toLong().toString() else "%.2e".format(d)
        return """{"system":"$name","automata":${members.size},"upper":${n(upperBound)},"hier":${n(hierarchyBound)},"P":$reachable,"K":$withoutMemory,""" +
            (if (complete) """"M":$minimal,"harmless":[${mem.filter { !it.observable }.joinToString(",") { "\"${it.automaton}\"" }}],""" +
                """"observable":[${mem.filter { it.observable }.joinToString(",") { "\"${it.automaton}\"" }}],"traps":${traps.size},""" else "") +
            """"dead_transitions":${deadTransitions.size},"transitions":${members.sumOf { byId.getValue(it).transitions.size }},"dead_states":${deadStates.size},"cases":$cases,"complete":$complete}"""
    }

    fun report(): String {
        val sb = StringBuilder(); fun line(t: String = "") { sb.appendLine(t) }
        fun n(d: Double) = if (d < 1e15) d.toLong().toString() else "%.2e".format(d)
        line("Автоматы: ${members.joinToString()}")
        line("1. РАЗМЕРЫ")
        line("   произведение чисел состояний:            ${n(upperBound)}")
        line("   предел для системы без памяти спящих (H): ${n(hierarchyBound)}")
        line("   достижимых сочетаний (P):                 $reachable")
        line("   без памяти спящих автоматов (K):          $withoutMemory")
        if (!complete) { line("   Обход оборван (больше $maxCases случаев): остальное не посчитано. Запустите по частям."); return sb.toString() }
        line("   состояний минимального автомата (M):      $minimal")
        if (reachable > hierarchyBound) line("   P > H: в системе есть память спящих автоматов (см. п. 2).")
        if (minimal < withoutMemory) line("   M < K: ${withoutMemory - minimal} сочетаний с разными состояниями активных автоматов ведут себя одинаково.")
        line("2. ПАМЯТЬ СПЯЩИХ АВТОМАТОВ")
        if (memory.isEmpty()) line("   Нет: вложенный автомат всегда засыпает в одном и том же состоянии.")
        for (m in memory) {
            if (!m.observable) line("   ${m.automaton}: безвредная. Состояние, в котором он заснул, никогда не влияет на поведение; его можно сбрасывать при выходе.")
            else { line("   ${m.automaton}: ВЛИЯЕТ НА ПОВЕДЕНИЕ. Проверьте, задумано ли это."); line("      ${m.witness}") }
        }
        line("3. ПЕРЕХОДЫ, КОТОРЫЕ НИКОГДА НЕ СРАБАТЫВАЮТ: ${deadTransitions.size} из ${members.sumOf { byId.getValue(it).transitions.size }}")
        deadTransitions.take(30).forEach { (m, t) -> line("   $m: ${name(m, t.fromStateId)} → ${name(m, t.toStateId)} по ${t.eventId}" + (if (t.inputIds.isEmpty()) "" else " [${t.inputIds.joinToString(" & ")}]")) }
        line("4. СОСТОЯНИЯ, В КОТОРЫЕ АВТОМАТ НИКОГДА НЕ ПОПАДАЕТ: ${deadStates.size}")
        deadStates.forEach { (m, q) -> line("   $m: ${name(m, q)}") }
        line("5. СОЧЕТАНИЯ, ИЗ КОТОРЫХ НЕТ ВЫХОДА: ${traps.size}")
        traps.take(10).forEach { s -> line("   " + members.indices.joinToString(", ") { "${members[it]}=${name(members[it], states[s][it])}" } + ". Как попасть: ${pathTo(s)}") }
        return sb.toString()
    }
}

fun main(args: Array<String>) {
    val system = systemFromJson(File(args[0]).readText()).automata
    val root = args.getOrNull(1)
    val f = Findings(system, if (root == null) system.map { it.id.first() } else partOf(system, root),
        maxCases = System.getProperty("maxCases")?.toLong() ?: 4_000_000)
    println(f.report())
    println("STAT " + f.stat(File(args[0]).nameWithoutExtension + (root?.let { ":$it" } ?: "")))
}
