// Product of several automata built at once: only the combinations of states that are really reachable are visited,
// and every step is made by the rules of the original system (the same as in Modulator.kt). Conditions are not
// enumerated: a step is repeated with both values of a condition only when a guard asks for it. The result is the
// same automaton that the pairwise multiplication builds (theorem product_equiv in lean/FsmProduct), without the
// large intermediate products and without its limits (several addressed events in one transition, late guards).
//
// A part of a system can be built too: `members` are an automaton nested in the rest of the system and everything
// nested in it. Conditions on automata outside of the part stay in the guards, events for them stay in the outputs.
// Large systems whose parts work independently are better checked by parts: the sizes of the parts add up instead
// of being multiplied.

private class Ask(val literal: String) : RuntimeException(null, null, false, false)

class ReachableProduct(private val system: List<Automaton>, private val members: List<String> = system.map { it.id.first() }) {
    private val byId = system.flatMap { a -> a.id.map { it to a } }.toMap()
    private val inside = members.map { byId.getValue(it) }
    private val index = members.withIndex().associate { (i, m) -> m to i }
    private val ev = inside.map { a -> a.events.associateBy { it.id } }

    // conditions: name of the positive literal -> value; stateLits: the same for states of automata outside
    private var known: Map<String, Boolean> = mapOf()
    private val outerState = HashMap<String, AutomationStateEventInput>()
    private lateinit var cur: IntArray

    /** Transitions of the original automata that are treated as absent (what would change without them). */
    var disabled: Set<java.util.UUID> = setOf()
    private val fired = ArrayList<Pair<String, Transition>>()
    private lateinit var out: MutableList<EventInput>

    private fun value(name: String): Boolean {
        known[name]?.let { return it }
        // two different states of one outer automaton exclude each other
        outerState[name]?.let { s ->
            if (known.any { (n, v) -> v && outerState[n]?.let { it.automationId == s.automationId && it.stateId != s.stateId } == true }) return false
        }
        throw Ask(name)
    }

    private fun holds(e: EventInput): Boolean = when (e) {
        is EnvironmentEventInput -> if (e.id.startsWith("!")) !value(e.id.drop(1)) else value(e.id)
        is AutomationEventInput -> e.automationId !in byId
        is AutomationStateEventInput -> {
            val i = index[e.automationId]
            if (i != null) (cur[i] == e.stateId) == e.eq
            else if (e.automationId !in byId) true
            else {
                val name = "${e.automationId}=${e.stateId}"
                outerState.putIfAbsent(name, AutomationStateEventInput(name, null, e.automationId, e.stateId))
                value(name) == e.eq
            }
        }
    }

    private fun react(i: Int, event: String) {
        val a = inside[i]
        val from = a.getTransitionFromState(cur[i])
        val t = from.filter { it.eventId == event }.ifEmpty { from.filter { it.eventId == "*" } }
            .firstOrNull { t -> t.uuid !in disabled && t.inputIds.all { holds(ev[i].getValue(it)) } } ?: return
        fired += members[i] to t
        cur[i] = t.toStateId
        for (o in t.enterEventsId + a.getState(t.toStateId).enterEventsId) {
            val e = ev[i].getValue(o)
            val to = (e as? AutomationEventInput)?.let { index[it.automationId] }
            if (to != null) deliver(to, o, mutableSetOf()) else out.add(e)
        }
    }

    private fun nestedIn(i: Int, state: Int) = inside[i].getState(state).nestedFsmIds.distinct().mapNotNull { index[it] }

    private fun deliver(i: Int, event: String, seen: MutableSet<Int>) {
        if (!seen.add(i)) return
        val before = cur[i]
        react(i, event)
        nestedIn(i, before).forEach { deliver(it, event, seen) }
    }

    private fun visit(i: Int, event: String, seen: MutableSet<Int>) {
        if (!seen.add(i)) return
        nestedIn(i, cur[i]).forEach { visit(it, event, seen) }
        react(i, event)
    }

    /** Events the product receives, each with the way it comes in. */
    private fun inputs(): Map<String, () -> Unit> {
        val res = LinkedHashMap<String, () -> Unit>()
        val conditions = system.flatMap { a -> a.transitions.flatMap { it.inputIds } }.map { it.removePrefix("!") }.toSet()
        val triggers = inside.flatMap { a -> a.transitions.map { it.eventId } }.toSet()
        val anyEvent = "*" in triggers
        val external = system.flatMap { a -> a.events.filterIsInstance<EnvironmentEventInput>().map { it.id } }
            .filter { it.removePrefix("!") !in conditions }.toSet()
        val used = system.flatMap { a -> a.transitions.map { it.eventId } }.toSet()
        val nestedOutside = system.any { p -> p.id.first() !in index && p.states.any { s -> s.nestedFsmIds.any { it in index } } }
        // addressed to a member from outside
        for (s in system) if (s.id.first() !in index) s.events.filterIsInstance<AutomationEventInput>().forEach { e ->
            val to = index[e.automationId]
            if (to != null && (s.transitions.any { e.id in it.enterEventsId } || s.states.any { e.id in it.enterEventsId }))
                res[e.id] = { deliver(to, e.id, mutableSetOf()) }
        }
        for (e in external) if (e in triggers || (anyEvent && e in used)) {
            val direct = inside.indexOfFirst { a -> a.events.firstOrNull { it.id == e } is EnvironmentEventInput }
            val entry = if (nestedOutside) 0 else direct
            if (entry >= 0) {
                check(e !in res) { "event $e comes to the part both from the environment and from an automaton" }
                res[e] = { visit(entry, e, mutableSetOf()) }
            }
        }
        return res
    }

    /**
     * One step of the walk: from a combination of states (in the order of members) by [event] to another one;
     * [conditions] are only those the guards asked for; [fired] are the transitions of the original automata.
     */
    class Case(val from: List<Int>, val event: String, val conditions: Map<String, Boolean>, val to: List<Int>,
               val outputs: List<EventInput>, val fired: List<Pair<String, Transition>>)

    val start: List<Int> get() = inside.map { it.startStateId }

    /** Visits every reachable combination once; returns them in the order they are found. */
    fun walk(maxStates: Int = 100_000, onCase: (Case) -> Unit): Set<List<Int>> {
        val inputs = inputs()
        val seen = linkedSetOf(start)
        val queue = ArrayDeque(listOf(start))
        while (queue.isNotEmpty()) {
            val s = queue.removeFirst()
            for ((event, enter) in inputs) {
                val todo = ArrayDeque(listOf(mapOf<String, Boolean>()))
                while (todo.isNotEmpty()) {
                    val k = todo.removeLast()
                    known = k; cur = s.toIntArray(); out = mutableListOf(); fired.clear()
                    try { enter() } catch (a: Ask) {
                        todo += k + (a.literal to false); todo += k + (a.literal to true); continue
                    }
                    val next = cur.toList()
                    if (seen.add(next)) { queue += next; check(seen.size <= maxStates) { "more than $maxStates states" } }
                    onCase(Case(s, event, k, next, out, fired.toList()))
                }
            }
        }
        return seen
    }

    fun build(maxStates: Int = 100_000, simplify: Boolean = true): Automaton {
        val inputs = inputs()
        val ids = LinkedHashMap<List<Int>, Int>()
        ids[start] = 0
        val raw = ArrayList<Transition>()
        val literals = LinkedHashMap<String, EventInput>()
        walk(maxStates) { c ->
            if (c.to == c.from && c.outputs.isEmpty()) return@walk
            val from = ids.getValue(c.from)
            val to = ids.getOrPut(c.to) { ids.size }
            val guard = c.conditions.map { (n, v) ->
                val st = outerState[n]
                val id = if (v) n else if (st != null) n.replace("=", "!=") else "!$n"
                literals.getOrPut(id) { st?.copy(id = id, eq = v) ?: EnvironmentEventInput(id) }
                id
            }
            raw += Transition(from, to, c.event, guard, c.outputs.map { it.id })
            c.outputs.forEach { literals.putIfAbsent(it.id, it) }
        }
        val sender = system.firstOrNull { p -> p.id.first() !in index && p.states.any { st -> members[0] in st.nestedFsmIds } }?.id?.first()
        val events = inputs.keys.map { if (sender == null) EnvironmentEventInput(it) else AutomationEventInput(it, null, sender) } + literals.values
        val product = Automaton(
            name = inside.joinToString(" x ") { it.name }, id = members, startStateId = 0,
            states = ids.map { (c, id) ->
                State(name = c.withIndex().joinToString(" * ") { (i, q) -> inside[i].getState(q).name }, id = id,
                    nativeStateByAutomaton = members.zip(c).toMap())
            },
            transitions = raw, events = events.distinctBy { it.id },
        )
        return if (simplify) sameReactionToAnyEvent(simplifyGuards(product), inputs.keys) else product
    }
}

/** [root] and everything nested in it, in the order: parent first. */
fun partOf(system: List<Automaton>, root: String): List<String> {
    val byId = system.associateBy { it.id.first() }
    val res = linkedSetOf(root)
    val queue = ArrayDeque(listOf(root))
    while (queue.isNotEmpty()) byId.getValue(queue.removeFirst()).states.flatMap { it.nestedFsmIds }.forEach { if (it in byId && res.add(it)) queue += it }
    return res.toList()
}

/** The system in which every part (an automaton with everything nested in it) is replaced by its product. */
fun multiplyByParts(system: List<Automaton>, roots: List<String>): List<Automaton> {
    val parts = roots.associateWith { partOf(system, it) }
    val covered = parts.values.flatten()
    require(covered.size == covered.toSet().size) { "the parts share an automaton: $parts" }
    val products = roots.map { ReachableProduct(system, parts.getValue(it)).build() }
    return system.filter { it.id.first() !in covered } + products
}

/**
 * If several events cause the same reaction in a state, it is written once, for "*" (any event without a transition
 * of its own). An event of [events] without a reaction in this state gets an empty loop, so "*" does not catch it.
 */
fun sameReactionToAnyEvent(a: Automaton, events: Collection<String>): Automaton {
    val res = ArrayList<Transition>()
    for (s in a.states) {
        val byEvent = a.getTransitionFromState(s).groupBy { it.eventId }
        val groups = byEvent.entries.groupBy({ (_, ts) -> ts.map { Triple(it.toStateId, it.inputIds.toSet(), it.enterEventsId) } }, { it.key })
        val best = groups.entries.maxByOrNull { (reaction, evs) -> reaction.size * (evs.size - 1) }
        val silent = events.filter { it !in byEvent }
        if (best == null || "*" in byEvent || best.key.size * (best.value.size - 1) <= silent.size) {
            res += a.getTransitionFromState(s); continue
        }
        for ((e, ts) in byEvent) if (e !in best.value) res += ts
        silent.forEach { res += Transition(s.id, s.id, it) }
        res += byEvent.getValue(best.value[0]).map { it.copy(eventId = "*") }
    }
    return a.copy(transitions = res)
}
