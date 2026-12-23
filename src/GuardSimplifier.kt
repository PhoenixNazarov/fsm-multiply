// Simplification of the guards of a product automaton.
//
// The product keeps a guard as a conjunction of literals, so every disjunction becomes separate transitions,
// and each multiplication step combines them pairwise. Without simplification the number of transitions grows
// much faster than the number of states (the diesel generator: 251 states, 10 190 transitions after six steps,
// half of them repeating another transition with a wider guard). After each step the transitions of one state
// and one event are simplified without changing the behaviour (see simplifyBlock). Transitions whose guard can
// never hold (x and !x, a=s and a!=s, a=s1 and a=s2) are dropped as well.

private data class Lit(val v: String, val pos: Boolean)

private class GuardAlgebra(events: List<EventInput>) {
    private val byId = events.associateBy { it.id }
    private val idOf = HashMap<Lit, String>()

    fun lit(id: String): Lit {
        val l = when (val e = byId[id]) {
            is AutomationStateEventInput -> Lit("${e.automationId}=${e.stateId}", e.eq)
            is EnvironmentEventInput -> if (id.startsWith("!")) Lit(id.removePrefix("!"), false) else Lit(id, true)
            else -> Lit(id, true)
        }
        idOf.putIfAbsent(l, id)
        return l
    }

    fun id(l: Lit): String? = idOf[l]

    // Literal sets that never hold together: x and !x, a=s and a!=s, a=s1 and a=s2.
    fun contradictory(lits: Set<Lit>): Boolean {
        val value = HashMap<String, Boolean>()
        val stateOf = HashMap<String, String>()
        for (l in lits) {
            val prev = value.put(l.v, l.pos)
            if (prev != null && prev != l.pos) return true
            val eq = l.v.lastIndexOf('=')
            if (eq > 0 && l.pos && byIdIsState(l)) {
                val a = l.v.substring(0, eq)
                val s = l.v.substring(eq + 1)
                val other = stateOf.put(a, s)
                if (other != null && other != s) return true
            }
        }
        return false
    }

    private val stateVars = events.filterIsInstance<AutomationStateEventInput>()
        .map { "${it.automationId}=${it.stateId}" }.toSet()

    private fun byIdIsState(l: Lit) = l.v in stateVars
}

// One state and one event: the simulator fires the first transition whose guard holds. A step below changes
// nothing in the behaviour:
//  - a transition is dropped if an earlier one has a subset of its literals (it can never fire);
//  - a transition is dropped if a later one with the same target and outputs has a subset of its literals and
//    every transition in between with another effect never holds together with it;
//  - two transitions with the same effect whose guards differ in one literal (A and x, A and !x) are glued into
//    A at the place of the first one if every transition in between with another effect never holds together
//    with the second one.
// If the guards of different effects never hold together (the usual case), this minimises each group.
private fun simplifyBlock(alg: GuardAlgebra, block: List<Transition>): List<Transition> {
    data class Item(val t: Transition, val lits: Set<Lit>, val refs: List<java.util.UUID>)
    val items = block.map { Item(it, it.inputIds.map(alg::lit).toSet(), it.referencesUUID + it.uuid) }
        .filter { !alg.contradictory(it.lits) }.toMutableList()
    fun effect(x: Item) = x.t.toStateId to x.t.enterEventsId
    fun quiet(i: Int, k: Int, lits: Set<Lit>) = (i + 1 until k).all { j ->
        effect(items[j]) == effect(items[i]) || alg.contradictory(items[j].lits + lits)
    }
    var changed = true
    while (changed) {
        changed = false
        run pass@{
            for (k in items.indices) for (i in 0 until k) {
                val a = items[i]
                val b = items[k]
                if (b.lits.containsAll(a.lits)) {
                    items.removeAt(k); changed = true; return@pass
                }
                if (effect(a) != effect(b)) continue
                if (a.lits.containsAll(b.lits) && quiet(i, k, a.lits)) {
                    items[i] = b.copy(refs = a.refs + b.refs)
                    items.removeAt(k); changed = true; return@pass
                }
                if (a.lits.size == b.lits.size) {
                    val da = a.lits - b.lits
                    val db = b.lits - a.lits
                    if (da.size == 1 && db.size == 1 && da.first().v == db.first().v && quiet(i, k, b.lits)) {
                        items[i] = a.copy(lits = a.lits - da, refs = a.refs + b.refs)
                        items.removeAt(k); changed = true; return@pass
                    }
                }
            }
        }
    }
    return items.map { x ->
        if (x.lits == x.t.inputIds.map(alg::lit).toSet()) x.t
        else x.t.copy(inputIds = x.lits.map { alg.id(it) ?: error("no event for literal $it") }.sorted(),
            uuid = java.util.UUID.randomUUID(), referencesUUID = x.refs)
    }
}

fun simplifyGuards(automaton: Automaton): Automaton {
    val alg = GuardAlgebra(automaton.events)
    val blocks = LinkedHashMap<Pair<Int, String>, MutableList<Transition>>()
    for (t in automaton.transitions) blocks.getOrPut(t.fromStateId to t.eventId) { mutableListOf() }.add(t)
    return automaton.copy(transitions = blocks.values.flatMap { simplifyBlock(alg, it) })
}
