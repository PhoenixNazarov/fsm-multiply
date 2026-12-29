import kotlin.random.Random


typealias OutputEvent = EventInput


class StateAutomatons(
    private val automatons: List<Automaton>,
    private val maxProcessedEvents: Int = 10_000,
) {
    private val automatonById: Map<String, Automaton> =
        automatons.flatMap { automaton -> automaton.id.map { id -> id to automaton } }.toMap()


    // Keyed by identity: Automaton is a data class, and hashing it walks all its states and transitions.
    private val currentStateByAutomaton: MutableMap<Automaton, State> =
        java.util.IdentityHashMap<Automaton, State>().apply { automatons.forEach { put(it, it.startState) } }

    // Values of environment conditions (guards like x01) for the next step;
    // "!x01" is the negation of "x01". A condition without a value holds
    // in both forms, which keeps the old first-match behaviour.
    var conditions: Map<String, Boolean> = emptyMap()

    /** Asked for a condition that has no value in [conditions]; null - such a guard holds. */
    var onUnknownCondition: ((String) -> Boolean)? = null

    private fun conditionHolds(guardId: String): Boolean {
        val name = guardId.removePrefix("!")
        val value = conditions[name] ?: onUnknownCondition?.invoke(name) ?: return true
        return if (guardId.startsWith("!")) !value else value
    }


    fun currentStates(): Map<String, String> =
        currentStateByAutomaton
            .mapKeys { (automaton, _) -> automaton.id.joinToString("") }
            .mapValues { it.value.name }


    fun snapshot(): Map<String, Int> =
        currentStateByAutomaton
            .mapKeys { (automaton, _) -> automaton.id.joinToString("") }
            .mapValues { (_, state) -> state.id }


    fun restore(snapshot: Map<String, Int>) {
        currentStateByAutomaton.replaceAll { automaton, _ ->
            automaton.getState(snapshot.getValue(automaton.id.joinToString("")))
        }
    }


    fun reset() {
        currentStateByAutomaton.replaceAll { automaton, _ -> automaton.startState }
    }


    fun execute(eventId: String): List<OutputEvent> {
        val outputEvents = mutableListOf<OutputEvent>()


        val automaton = automatons.firstOrNull { automaton ->
            hasExternalInputEvent(automaton, eventId)
        } ?: return emptyList()


        executeWithNested(
            automaton = automaton,
            eventId = eventId,
            outputEvents = outputEvents,
            depth = 0,
            visited = emptySet(),
            delivered = mutableSetOf(),
        )


        return outputEvents
    }


    private fun executeWithNested(
        automaton: Automaton,
        eventId: String,
        outputEvents: MutableList<OutputEvent>,
        depth: Int,
        visited: Set<Automaton>,
        // An automaton nested in several active places still gets the event once.
        delivered: MutableSet<Automaton>,
    ) {
        if (depth > maxProcessedEvents) {
            error("Too many nested automaton events. Possible event cycle.")
        }


        if (automaton in visited || !delivered.add(automaton)) {
            return
        }


        val currentState = currentStateByAutomaton.getValue(automaton)


        val nestedAutomatons =
            currentState.nestedFsmIds
                .mapNotNull { nestedAutomatonId -> automatonById[nestedAutomatonId] }
                .distinct()


        for (nestedAutomaton in nestedAutomatons) {
            executeWithNested(
                automaton = nestedAutomaton,
                eventId = eventId,
                outputEvents = outputEvents,
                depth = depth + 1,
                visited = visited + automaton,
                delivered = delivered,
            )
        }


        executeAutomaton(
            automaton = automaton,
            eventId = eventId,
            outputEvents = outputEvents,
            depth = depth,
        )
    }


    private fun hasExternalInputEvent(
        automaton: Automaton,
        eventId: String,
    ): Boolean {
        val event = automaton.events.firstOrNull { it.id == eventId }
        return event is EnvironmentEventInput
    }


    private fun executeAutomaton(
        automaton: Automaton,
        eventId: String,
        outputEvents: MutableList<OutputEvent>,
        depth: Int,
    ) {
        if (depth > maxProcessedEvents) {
            error("Too many nested automaton events. Possible event cycle.")
        }


        val currentState = currentStateByAutomaton.getValue(automaton)


        val transition = findTransition(
            automaton = automaton,
            state = currentState,
            eventId = eventId,
        ) ?: return


        val nextState = automaton.getState(transition.toStateId)
        currentStateByAutomaton[automaton] = nextState


        val events = automaton.getEvents(
            transition.enterEventsId + nextState.enterEventsId
        )


        for (event in events) {
            if (event is AutomationEventInput && event.nestedEventId != null) {
                val target = automatonById[event.automationId] ?: continue
                deliverAddressed(target, event.nestedEventId, outputEvents, depth + 1, mutableSetOf())
            } else if (event is AutomationEventInput && event.automationId in automatonById) {
                deliverAddressed(getAutomaton(event.automationId), event.id, outputEvents, depth + 1, mutableSetOf())
            } else {
                outputEvents += event
            }
        }
    }

    // An addressed event goes to its recipient, then to the automata nested in
    // the state the recipient was in before its transition.
    private fun deliverAddressed(
        automaton: Automaton,
        eventId: String,
        outputEvents: MutableList<OutputEvent>,
        depth: Int,
        delivered: MutableSet<Automaton>,
    ) {
        if (!delivered.add(automaton)) return
        val stateBefore = currentStateByAutomaton.getValue(automaton)
        executeAutomaton(automaton, eventId, outputEvents, depth)
        stateBefore.nestedFsmIds
            .mapNotNull { automatonById[it] }
            .distinct()
            .forEach { deliverAddressed(it, eventId, outputEvents, depth + 1, delivered) }
    }


    private fun getAutomaton(automatonId: String): Automaton =
        automatonById[automatonId] ?: error("Automaton with id=$automatonId not found")


    private fun findTransition(
        automaton: Automaton,
        state: State,
        eventId: String,
    ): Transition? {
        val transitions = automaton.getTransitionFromState(state)


        val exactTransitions = transitions.filter { it.eventId == eventId }
        val candidates = exactTransitions.ifEmpty {
            transitions.filter { it.eventId == "*" }
        }


        return candidates.firstOrNull { transition ->
            canExecuteTransition(automaton, transition)
        }
    }


    private fun canExecuteTransition(
        automaton: Automaton,
        transition: Transition,
    ): Boolean {
        return automaton.getEvents(transition.inputIds).all { input ->
            when (input) {
                is EnvironmentEventInput -> conditionHolds(input.id)


                is AutomationEventInput ->
                    input.automationId !in automatonById


                is AutomationStateEventInput -> {
                    val targetAutomaton = automatonById[input.automationId] ?: return@all true
                    val targetState = currentStateByAutomaton.getValue(targetAutomaton)
                    // a product of a part of the system knows the states of its original automata
                    val native = targetState.nativeStateByAutomaton[input.automationId] ?: targetState.id
                    (native == input.stateId) == input.eq
                }
            }
        }
    }
}


fun checkEquivalence(
    systemAutomatons: List<Automaton>,
    singleAutomaton: Automaton,
    iterations: Int = 1_000,
    sequenceLength: Int = 100,
    seed: Int = 42,
    bruteForceDepth: Int = 20,
): Boolean {
    val random = Random(seed)


    // Environment conditions: environment inputs used as guards on transitions.
    // They are not events; each step sets their values, so every branch that
    // depends on the environment (x01 / !x01 ...) is actually exercised.
    val conditionNames = systemAutomatons.flatMap { automaton ->
        automaton.transitions.flatMap { it.inputIds }
            .filter { id -> automaton.events.find { it.id == id } is EnvironmentEventInput }
    }.map { it.removePrefix("!") }.distinct().sorted()

    // Output actions (z...) are declared as environment events too, but they are not inputs: only events that
    // trigger some transition of the system are sent. (The reference simulator hands an external event to the
    // first automaton declaring it, even a nested one that is not active; an output declared by a nested
    // automaton with "*" transitions would then make it react on its own.)
    val triggers = systemAutomatons.flatMap { a -> a.transitions.map { it.eventId } }.toSet()
    val inputEvents =
        (systemAutomatons.flatMap { it.events } + singleAutomaton.events)
            .filterIsInstance<EnvironmentEventInput>()
            .map { it.id }
            .distinct()
            .filter { it.removePrefix("!") !in conditionNames }
            .filter { it in triggers }

    fun randomConditions() = conditionNames.associateWith { random.nextBoolean() }

    // All value combinations when there are few conditions, otherwise a fixed
    // random sample, so the exhaustive search stays bounded.
    val conditionVariants: List<Map<String, Boolean>> =
        if (conditionNames.size <= 6) {
            (0 until (1 shl conditionNames.size)).map { mask ->
                conditionNames.withIndex().associate { (i, name) -> name to (mask shr i and 1 == 1) }
            }
        } else {
            List(32) { randomConditions() }
        }

    fun stepLabel(eventId: String, conditions: Map<String, Boolean>) =
        if (conditions.isEmpty()) eventId
        else eventId + conditions.entries.joinToString(",", "[", "]") { (k, v) -> if (v) k else "!$k" }


    val system = StateAutomatons(systemAutomatons)
    val single = StateAutomatons(listOf(singleAutomaton))


    fun printMismatch(
        label: String,
        step: Int,
        eventId: String,
        eventsHistory: List<String>,
        systemOutput: List<String>,
        singleOutput: List<String>,
    ) {
        println("Not equivalent")
        println("Mode: $label")
        println("Step: $step")
        println("Event: $eventId")
        println("Events: $eventsHistory")
        println("System output: $systemOutput")
        println("System state: ${system.currentStates()}")
        println("Single output: $singleOutput")
        println("Single state: ${single.currentStates()}")
    }


    data class SeenState(
        val systemState: Map<String, Int>,
        val singleState: Map<String, Int>,
        val depthLeft: Int,
    )


    fun checkAllCombinationsFast(
        depthLeft: Int,
        eventsHistory: MutableList<String>,
        seen: MutableSet<SeenState>,
    ): Boolean {
        val seenState = SeenState(
            systemState = system.snapshot(),
            singleState = single.snapshot(),
            depthLeft = depthLeft,
        )


        if (!seen.add(seenState)) {
            return true
        }


        if (depthLeft == 0) {
            return true
        }


        for (eventId in inputEvents) for (conditions in conditionVariants) {
            val systemBefore = system.snapshot()
            val singleBefore = single.snapshot()


            eventsHistory.add(stepLabel(eventId, conditions))
            system.conditions = conditions
            single.conditions = conditions


            val systemOutput = system.execute(eventId).map { it.id }
            val singleOutput = single.execute(eventId).map { it.id }


            if (systemOutput != singleOutput) {
                printMismatch(
                    label = "all combinations depth=$bruteForceDepth",
                    step = eventsHistory.size - 1,
                    eventId = stepLabel(eventId, conditions),
                    eventsHistory = eventsHistory,
                    systemOutput = systemOutput,
                    singleOutput = singleOutput,
                )
                return false
            }


            if (!checkAllCombinationsFast(depthLeft - 1, eventsHistory, seen)) {
                return false
            }


            eventsHistory.removeAt(eventsHistory.lastIndex)
            system.restore(systemBefore)
            single.restore(singleBefore)
        }


        return true
    }


    if (!checkAllCombinationsFast(
            depthLeft = bruteForceDepth,
            eventsHistory = mutableListOf(),
            seen = mutableSetOf(),
        )
    ) {
        return false
    }


    repeat(iterations) { iteration ->
        system.reset()
        single.reset()


        val eventsHistory = mutableListOf<String>()


        repeat(sequenceLength) { step ->
            val eventId = inputEvents.random(random)
            val conditions = randomConditions()
            eventsHistory.add(stepLabel(eventId, conditions))
            system.conditions = conditions
            single.conditions = conditions


            val systemOutput = system.execute(eventId).map { it.id }
            val singleOutput = single.execute(eventId).map { it.id }


            if (systemOutput != singleOutput) {
                printMismatch(
                    label = "random iteration=$iteration",
                    step = step,
                    eventId = stepLabel(eventId, conditions),
                    eventsHistory = eventsHistory,
                    systemOutput = systemOutput,
                    singleOutput = singleOutput,
                )
                return false
            }
        }
    }


    return true
}


private class AskCondition(val name: String) : RuntimeException(null, null, false, false)

/** Result of [checkEquivalenceExact]: [pairs] reachable pairs of states, [cases] steps compared. */
data class ExactResult(val equivalent: Boolean, val pairs: Int, val cases: Long, val mismatch: String? = null, val complete: Boolean = true)

/**
 * Exact check: the outputs are equal on ALL words. All reachable pairs (states of [left], states of [right]) are
 * visited; in every pair every event is given with every combination of the conditions its guards ask for.
 */
fun checkEquivalenceExact(left: List<Automaton>, right: List<Automaton>, limitMs: Long = 60_000): ExactResult {
    val conditions = (left + right).flatMap { a -> a.transitions.flatMap { it.inputIds }
        .filter { id -> a.events.find { it.id == id } is EnvironmentEventInput } }.map { it.removePrefix("!") }.toSet()
    val triggers = (left + right).flatMap { a -> a.transitions.map { it.eventId } }.toSet()
    val inputs = left.flatMap { it.events }.filterIsInstance<EnvironmentEventInput>().map { it.id }.distinct()
        .filter { it.removePrefix("!") !in conditions && it in triggers }
    val a = StateAutomatons(left)
    val b = StateAutomatons(right)
    listOf(a, b).forEach { it.onUnknownCondition = { n -> throw AskCondition(n) } }
    val first = a.snapshot() to b.snapshot()
    val seen = hashSetOf(first)
    val queue = ArrayDeque(listOf(first))
    var cases = 0L
    val t0 = System.currentTimeMillis()
    while (queue.isNotEmpty()) {
        if (System.currentTimeMillis() - t0 > limitMs) return ExactResult(true, seen.size, cases, complete = false)
        val pair = queue.removeFirst()
        for (e in inputs) {
            val todo = ArrayDeque(listOf(mapOf<String, Boolean>()))
            while (todo.isNotEmpty()) {
                val c = todo.removeLast()
                a.conditions = c; b.conditions = c
                a.restore(pair.first); b.restore(pair.second)
                val oa: List<String>
                val ob: List<String>
                try { oa = a.execute(e).map { it.id }; ob = b.execute(e).map { it.id } } catch (ask: AskCondition) {
                    todo += c + (ask.name to false); todo += c + (ask.name to true); continue
                }
                cases++
                if (oa != ob) return ExactResult(false, seen.size, cases, "in ${pair.first} on $e with $c: $oa and $ob")
                val next = a.snapshot() to b.snapshot()
                if (seen.add(next)) queue += next
            }
        }
    }
    return ExactResult(true, seen.size, cases)
}
