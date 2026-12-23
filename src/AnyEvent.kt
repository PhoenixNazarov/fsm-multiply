// "*" (any event): a transition on "*" fires on an event for which the current state has no transition of its
// own (the reference simulator, findTransition). The multiplier handles concrete events only, so before
// multiplication "*" is replaced, state by state, by copies of the "*" transitions for every event the
// automaton can receive and the state does not handle itself. The behaviour of the system is unchanged.
//
// An automaton receives: the external events (the root automaton), every event its parent automaton receives
// (an event reaches the automata nested in the current state first), and the events addressed to it.

private fun Automaton.key() = id.first()

private fun outputsOf(a: Automaton): Set<String> =
    (a.transitions.flatMap { it.enterEventsId } + a.states.flatMap { it.enterEventsId }).toSet()

fun expandAnyEvent(system: List<Automaton>): List<Automaton> {
    if (system.none { a -> a.transitions.any { it.eventId == "*" } }) return system
    val byId = system.associateBy { it.key() }
    val parents = system.associate { a ->
        a.key() to system.filter { p -> p.states.any { s -> a.key() in s.nestedFsmIds } }.map { it.key() }
    }
    val triggers = system.flatMap { a -> a.transitions.map { it.eventId } }.toSet() - "*"
    // addressed[b] = (event id, sender) of the events other automata address to b
    val addressed = system.flatMap { s ->
        val out = outputsOf(s)
        s.events.filterIsInstance<AutomationEventInput>()
            .filter { it.id in out && it.automationId in byId && it.automationId != s.key() }
            .map { it.automationId to (it.id to s.key()) }
    }.groupBy({ it.first }, { it.second })

    val received = HashMap<String, Set<String>>()
    fun receivedBy(id: String, seen: Set<String> = setOf()): Set<String> = received.getOrPut(id) {
        val a = byId.getValue(id)
        val own = (addressed[id] ?: listOf()).map { it.first }
        val external = if (parents.getValue(id).isEmpty())
            a.events.filterIsInstance<EnvironmentEventInput>().map { it.id }.filter { it in triggers }
        else listOf()
        val inherited = parents.getValue(id).filter { it !in seen }.flatMap { receivedBy(it, seen + id) }
        (own + external + inherited).toSet() - "*"
    }

    return system.map { a ->
        val star = a.transitions.filter { it.eventId == "*" }
        if (star.isEmpty()) return@map a
        val starEvent = a.events.firstOrNull { it.id == "*" }
        val events = a.events.toMutableList()
        val declared = events.map { it.id }.toMutableSet()
        val incoming = receivedBy(a.key())
        for (e in incoming.sorted()) {
            if (e in declared) continue
            val sender = addressed[a.key()]?.firstOrNull { it.first == e }?.second
            events += when {
                sender != null -> AutomationEventInput(e, null, sender)
                starEvent is AutomationEventInput -> starEvent.copy(id = e)
                else -> EnvironmentEventInput(e)
            }
            declared += e
        }
        val transitions = ArrayList<Transition>()
        for (t in a.transitions) if (t.eventId != "*") transitions += t
        for (s in a.states) {
            val own = a.transitions.filter { it.fromStateId == s.id && it.eventId != "*" }.map { it.eventId }.toSet()
            val starHere = star.filter { it.fromStateId == s.id }
            if (starHere.isEmpty()) continue
            for (e in incoming.sorted()) {
                if (e in own) continue
                starHere.forEach { transitions += it.copy(eventId = e, uuid = java.util.UUID.randomUUID()) }
            }
        }
        a.copy(events = events, transitions = transitions)
    }
}

// Actions on entering a state of a nested automaton were lost by the multiplier (a nested automaton entering a
// state with an output "zb": the system outputs zb, the product does not). The simulator emits them right after the
// outputs of the transition that enters the state, so they are moved to the end of every transition into the
// state; the behaviour of the system is unchanged.
fun moveNestedEntryActions(system: List<Automaton>): List<Automaton> {
    val nested = system.flatMap { a -> a.states.flatMap { it.nestedFsmIds } }.toSet()
    return system.map { a ->
        if (a.id.none { it in nested } || a.states.all { it.enterEventsId.isEmpty() }) return@map a
        val entry = a.states.associate { it.id to it.enterEventsId }
        a.copy(
            states = a.states.map { it.copy(enterEventsId = listOf()) },
            transitions = a.transitions.map { t ->
                val add = entry[t.toStateId] ?: listOf()
                if (add.isEmpty()) t else t.copy(enterEventsId = t.enterEventsId + add)
            },
        )
    }
}

/** The system as the multiplier takes it: "*" replaced by concrete events, entry actions of nested automata moved to transitions. */
fun prepareForProduct(system: List<Automaton>): List<Automaton> = moveNestedEntryActions(expandAnyEvent(system))
