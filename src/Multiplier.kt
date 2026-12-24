// Refinement 2 (nested list of a product state): the automata nested in `owner`'s
// current state are added to the new product state only while `owner` itself can
// react. If `companion` never nests `owner`, `owner` is always active and its list
// is taken unconditionally. Otherwise the list counts only while `companion`'s
// current state nests `owner` (e.g. A4 nested in A3 counts only while A3 is
// nested in the current state of A0).
private fun nestedFsmContribution(owner: CalculateAutomaton, companion: CalculateAutomaton): List<String> {
    val ownIds = owner.state.nestedFsmIds
    if (ownIds.isEmpty()) return ownIds
    val everConditionallyNestedByCompanion =
        companion.automaton.states.any { st -> st.nestedFsmIds.any { it in owner.automaton.id } }
    if (!everConditionallyNestedByCompanion) return ownIds
    return if (owner.automaton.id.any { it in companion.state.nestedFsmIds }) ownIds else listOf()
}

private fun satisfiable(transitions: List<Transition>): Boolean {
    val literals = transitions.flatMap { it.inputIds }.toSet()
    return literals.none { it.startsWith("!") && it.removePrefix("!") in literals }
}

class Multiplier(
    private val automaton1: Automaton,
    private val automaton2: Automaton,
    // simplify the guards of the product (see GuardSimplifier.kt); off only to check the simplification itself
    private val simplify: Boolean = true,
) {
    private val pendingEvents = mutableSetOf<AutomationEventInput>()
    private val pendingTransitions = mutableMapOf<String, Transition>()
    private val guardTransitions = mutableMapOf<String, Transition>()
    private val syntheticConditions = mutableSetOf<EventInput>()

    // Conditions under which none of the matched transitions of the handle can fire, as a disjunction of
    // conjunctions: not (g1 or g2 ...) in DNF, built term by term with contradictory and absorbed terms removed.
    // A term holds environment conditions (x01 / !x01) and conditions on the state of automata not yet in the
    // product (y7=2 / y7!=2): those are not known at this step. (Conditions on automata already in the product
    // hold for the matched transitions.) Before, only environment conditions were taken and all value
    // combinations were enumerated, up to 10 conditions: a transition guarded only by y7=2 counted as
    // unconditional, and the "does not react" case - with the reaction of the parent - was lost.
    private fun uncoveredConditions(
        handle: CalculateAutomaton,
        matched: List<CalculateAutomatonSubSpawn>,
    ): List<List<String>> {
        val present = automaton1.id + automaton2.id
        val byId = HashMap<String, EventInput>()
        (automaton1.events + automaton2.events + handle.automaton.events + syntheticConditions).forEach { byId.putIfAbsent(it.id, it) }
        val terms = matched.map { spawn ->
            handle.getEvents(spawn.transition.inputIds).mapNotNull { e ->
                when (e) {
                    is EnvironmentEventInput -> e.id
                    is AutomationStateEventInput -> if (e.automationId in present) null else e.id
                    else -> null
                }
            }.toSet()
        }
        if (terms.any { it.isEmpty() }) return listOf()
        fun neg(id: String): String {
            val e = byId[id]
            if (e is AutomationStateEventInput) {
                val other = byId.values.filterIsInstance<AutomationStateEventInput>()
                    .firstOrNull { it.automationId == e.automationId && it.stateId == e.stateId && it.eq != e.eq }
                if (other != null) return other.id
                val nid = "${e.automationId}${if (e.eq) "!=" else "="}${e.stateId}"
                val ne = AutomationStateEventInput(nid, null, e.automationId, e.stateId, !e.eq)
                syntheticConditions += ne
                byId[nid] = ne
                return nid
            }
            return if (id.startsWith("!")) id.removePrefix("!") else "!$id"
        }
        fun contradictory(c: Set<String>): Boolean {
            val st = c.mapNotNull { byId[it] as? AutomationStateEventInput }
            return c.any { !it.startsWith("!") && "!$it" in c } ||
                st.any { a -> st.any { b -> a.automationId == b.automationId &&
                    ((a.stateId == b.stateId && a.eq != b.eq) || (a.eq && b.eq && a.stateId != b.stateId)) } }
        }
        var out: List<Set<String>> = listOf(setOf())
        for (t in terms) {
            val next = out.flatMap { o -> t.map { l -> o + neg(l) } }.filter { !contradictory(it) }.distinct()
            out = next.filter { c -> next.none { o -> o !== c && o.size < c.size && c.containsAll(o) } }
            if (out.isEmpty()) return listOf()
        }
        return out.map { it.sorted() }
    }

    // When the handle's transitions on this event do not cover every
    // combination of environment conditions, the handle simply does not react
    // under the remaining ones - but automata nested in it still do. Such a
    // combination becomes its own product transition: the nested reaction,
    // guarded by that combination, with the handle staying in its state.
    private fun uncoveredNestedReactions(
        pairs: List<Pair<CalculateAutomatonSpawn2, List<Transition>>>,
    ): List<CalculateAutomatonExecution> = pairs.flatMap { (spawn, nestedTransitions) ->
        if (nestedTransitions.isEmpty()) return@flatMap listOf()
        val matched = spawn.makeSubSpawns()
        if (matched.isEmpty()) return@flatMap listOf()
        uncoveredConditions(spawn.handleCalculateAutomaton, matched).map { literals ->
            val declared = (automaton1.events + automaton2.events + syntheticConditions).map { it.id }.toSet()
            literals.filter { it !in declared }.forEach { syntheticConditions += EnvironmentEventInput(it) }
            val guard = guardTransitions.getOrPut(spawn.event.id + literals) {
                Transition(fromStateId = -1, toStateId = -1, eventId = spawn.event.id, inputIds = literals)
            }
            CalculateAutomatonExecution(
                state = CalculateStateWithEntries(spawn.handleCalculateAutomaton, spawn.subCalculateAutomaton),
                transitions = nestedTransitions + guard,
            )
        }
    }

    // A nested automaton whose transitions on this event do not cover every
    // combination of environment conditions does not react under the remaining
    // ones. Its parent may still react then, so the "nested automaton stays"
    // alternative, guarded by such a combination, is returned to the parent
    // next to the nested automaton's own transitions.
    private fun idleUnderUncovered(
        pairs: List<Pair<CalculateAutomatonSpawn2, List<Transition>>>,
    ): List<CalculateAutomatonExecution> = pairs.flatMap { (spawn, nestedTransitions) ->
        if (nestedTransitions.isNotEmpty()) return@flatMap listOf()
        val matched = spawn.makeSubSpawns()
        if (matched.isEmpty()) return@flatMap listOf()
        uncoveredConditions(spawn.handleCalculateAutomaton, matched).map { literals ->
            val declared = (automaton1.events + automaton2.events + syntheticConditions).map { it.id }.toSet()
            literals.filter { it !in declared }.forEach { syntheticConditions += EnvironmentEventInput(it) }
            val guard = guardTransitions.getOrPut(spawn.event.id + literals) {
                Transition(fromStateId = -1, toStateId = -1, eventId = spawn.event.id, inputIds = literals)
            }
            CalculateAutomatonExecution(
                state = CalculateStateWithEntries(spawn.handleCalculateAutomaton, spawn.subCalculateAutomaton),
                transitions = listOf(guard),
            )
        }
    }

    // The outputs of a receiver belong to the place of the addressed event in the outputs of the sender, not to the
    // end of the step. A delivered reaction is put between two marks; outputsOf puts it in the right place.
    private val marks = mutableMapOf<String, Transition>()
    private fun mark(id: String) = marks.getOrPut(id) { Transition(fromStateId = -3, toStateId = -3, eventId = id) }
    private fun delivered(event: AutomationEventInput, reaction: List<Transition>) =
        if (reaction.isEmpty()) listOf() else listOf(mark("<" + event.id)) + reaction + mark(">")

    private fun outputsOf(transitions: List<Transition>): List<String> {
        var i = 0
        fun block(): MutableList<String> {
            val out = mutableListOf<String>()
            while (i < transitions.size) {
                val t = transitions[i++]
                if (t.fromStateId != -3) out += t.enterEventsId
                else if (t.eventId == ">") return out
                else {
                    val inner = block()
                    val at = out.indexOf(t.eventId.drop(1))
                    if (at >= 0) out.addAll(at + 1, inner) else out += inner
                }
            }
            return out
        }
        return block()
    }

    private fun deliveryEvent(event: AutomationEventInput) =
        if (event.nestedEventId != null) event.copy(id = event.nestedEventId) else event

    // An addressed event delivered to X also reaches the automata nested in the
    // state X was in before its transition. Those not yet multiplied in get a
    // pending marker on this transition; when such an automaton joins, the
    // marker is resolved like an ordinary addressed event, so its reaction ends
    // up in the same product transition as X's. Automata nested in X that were
    // multiplied in before X are not handled: a nested automaton must be
    // multiplied after its parent, otherwise its reaction is silently lost.
    private fun pendingNestedDeliveries(
        recipientSide: CalculateAutomaton,
        delivered: AutomationEventInput,
    ): List<Transition> {
        val baseId = delivered.nestedEventId ?: delivered.id
        val nested = recipientSide.state.nestedByAutomaton[delivered.automationId] ?: return listOf()
        val present = automaton1.id + automaton2.id
        return nested.filter { it !in present }.map { nestedId ->
            val marker = AutomationEventInput("$baseId@$nestedId", null, nestedId, baseId)
            pendingEvents += marker
            // One instance per marker, so identical paths stay equal and deduplicate.
            pendingTransitions.getOrPut(marker.id) {
                Transition(fromStateId = -1, toStateId = -1, eventId = baseId, enterEventsId = listOf(marker.id))
            }
        }
    }

    // Nesting is only a meaningful (product-computable) relation when it forms
    // a DAG: "A nested in B's current state" triggers a role swap that makes B
    // the handle and recurses to look for what's nested inside B. If A and B
    // also nest each other (directly, as here, or through a longer cycle),
    // this swap flips back and forth forever - there is no well-defined
    // product state for "A contains B and B contains A" at the same time, so
    // this isn't a case the algorithm should try to resolve. `visitedHandleIds`
    // tracks which automatons have already played "handle" in this chain of
    // swaps for the CURRENT event; seeing one again means a cycle, and we fail
    // with a clear error instead of recursing until the stack overflows.
    private fun executeSpawn(
        calculateAutomatonSpawn: CalculateAutomatonSpawn2,
        visitedHandleIds: Set<String> = emptySet(),
        asNested: Boolean = false,
    ): List<CalculateAutomatonExecution> {
        val calculateAutomatonSpawns = mutableListOf<Pair<CalculateAutomatonSpawn2, List<Transition>>>()
        if (calculateAutomatonSpawn.subCalculateAutomaton.automaton.id.any { it in calculateAutomatonSpawn.handleCalculateAutomaton.state.nestedFsmIds }) {
            val handleIds = calculateAutomatonSpawn.handleCalculateAutomaton.automaton.id
            if (handleIds.any { it in visitedHandleIds }) {
                error(
                    "Circular nesting detected involving ${handleIds.joinToString(",")}: " +
                        "an automaton cannot be nested (directly or transitively) inside something " +
                        "that is itself nested inside it. This also happens when a nested automaton " +
                        "is multiplied before its parent - multiply it after the parent."
                )
            }
            val nestedProcess = executeSpawn(
                calculateAutomatonSpawn.copy(
                    handleCalculateAutomaton = calculateAutomatonSpawn.subCalculateAutomaton,
                    subCalculateAutomaton = calculateAutomatonSpawn.handleCalculateAutomaton,
                ),
                visitedHandleIds + handleIds,
                asNested = true,
            )
            calculateAutomatonSpawns.addAll(
                nestedProcess.map {
                    Pair(
                        CalculateAutomatonSpawn2(
                            handleCalculateAutomaton = it.state.second,
                            subCalculateAutomaton = it.state.first,
                            event = calculateAutomatonSpawn.event
                        ), it.transitions
                    )
                }
            )
        } else {
            calculateAutomatonSpawns.add(Pair(calculateAutomatonSpawn, listOf()))
        }
        val subSpawns = calculateAutomatonSpawns.flatMap {
            val subSpawns = it.first.makeSubSpawns()

            subSpawns.map { subSpawn ->
                subSpawn.copy(transitions = (it.second + subSpawn.transitions).toMutableList())
            }
        }
        if (subSpawns.isEmpty()) {
            return calculateAutomatonSpawns.map {
                CalculateAutomatonExecution(
                    state = CalculateStateWithEntries(
                        it.first.handleCalculateAutomaton,
                        it.first.subCalculateAutomaton,
                    ),
                    transitions = it.second
                )
            }
        }
        val nextSubSpawns = mutableListOf<CalculateAutomatonSubSpawn>()

        // Transition Events
        for (subSpawn in subSpawns) {
            val automateTransitionEvents =
                calculateAutomatonSpawn.handleCalculateAutomaton.getEvents(subSpawn.transition.enterEventsId)
                    .filterIsInstance<AutomationEventInput>()
                    .filter { it.automationId in calculateAutomatonSpawn.subCalculateAutomaton.automaton.id }
            if (automateTransitionEvents.isEmpty()) {
                nextSubSpawns.add(subSpawn)
            }
            for (it in automateTransitionEvents) {
                val event = it
                val pending = pendingNestedDeliveries(subSpawn.second, it)
                val nextStates = executeSpawn(
                    CalculateAutomatonSpawn2(
                        handleCalculateAutomaton = subSpawn.second,
                        subCalculateAutomaton = subSpawn.first,
                        event = deliveryEvent(it)
                    )
                )
                nextSubSpawns.addAll(nextStates.map {
                    subSpawn.copy(
                        first = it.state.second,
                        second = it.state.first,
                        stateEvents = subSpawn.stateEvents + it.state.enterEvents
                    ).apply {
                        transitions.addAll(delivered(event, it.transitions + pending))
                    }
                })
                break // TODO: MAYBE FIX
            }
        }

        // Change State
        val changedStates = nextSubSpawns.map {
            it.copy(
                first = it.first.copy(state = it.state),
                second = it.second,
                stateEvents = (it.stateEvents + it.first.getEvents(it.state.enterEventsId)
                    .filter { it2 -> filterEvent(it.first, it.second, it2) }
                        )
            )
        }

        val resultSubSpawns = mutableListOf<CalculateAutomatonSubSpawn>()

        // StateEvents
        for (setState in changedStates) {
            val automateStateEvents =
                calculateAutomatonSpawn.handleCalculateAutomaton.getEvents(setState.state.enterEventsId)
                    .filterIsInstance<AutomationEventInput>()
                    .filter { it.automationId in calculateAutomatonSpawn.subCalculateAutomaton.automaton.id }
            if (automateStateEvents.isEmpty()) {
                resultSubSpawns.add(setState)
            }
            for (it in automateStateEvents) {
                val event = it
                val pending = pendingNestedDeliveries(setState.second, it)
                val calculateSpawns = executeSpawn(
                    CalculateAutomatonSpawn2(
                        handleCalculateAutomaton = setState.second,
                        subCalculateAutomaton = setState.first,
                        event = deliveryEvent(it)
                    )
                )
                resultSubSpawns.addAll(calculateSpawns.map {
                    setState.copy(
                        first = it.state.second,
                        second = it.state.first,
                        stateEvents = setState.stateEvents + it.state.enterEvents
                    ).apply {
                        transitions.addAll(delivered(event, it.transitions + pending))
                    }
                })
                break // TODO: FIX
            }
        }

        return resultSubSpawns.map {
            CalculateAutomatonExecution(
                state = CalculateStateWithEntries(it.first, it.second, it.stateEvents), transitions = it.transitions
            )
        } + uncoveredNestedReactions(calculateAutomatonSpawns) +
            (if (asNested) idleUnderUncovered(calculateAutomatonSpawns) else listOf())
    }

    fun multiply(): Automaton {
        val calc = createCalculateStateWithEntries(
            CalculateAutomaton(automaton = automaton1, state = automaton1.startState),
            CalculateAutomaton(automaton = automaton2, state = automaton2.startState),
            (automaton1.getEvents(automaton1.startState.enterEventsId) + automaton2.getEvents(automaton2.startState.enterEventsId)).toSet()
        )

        val stack = ArrayDeque(listOf(CalculateAutomatonExecution(state = calc)))
        val executions = mutableSetOf<CalculateAutomatonExecution>()
        // The outgoing transitions of a product state depend on the state only, not on the transition that led to
        // it, so every state is expanded once.
        val expanded = HashSet<CalculateStateWithEntries>()
        val calculateTransitions =
            mutableMapOf<CalculateStateWithEntries, MutableMap<CalculateStateWithEntries, MutableSet<List<Transition>>>>()
        while (stack.isNotEmpty()) {
            var process = stack.removeFirst()
            if (process.state.first.automaton.id.joinToString(",") > process.state.second.automaton.id.joinToString(",")) {
                process = process.copy(
                    state = CalculateStateWithEntries(
                        process.state.second,
                        process.state.first,
                        enterEvents = process.state.enterEvents
                    )
                )
            }
            if (!expanded.add(process.state)) {
                continue
            }
            executions.add(process)

            val envSpawns =
                process.state.first.getSpawn(process.state.second) + process.state.second.getSpawn(process.state.first)

            // A combination whose guard needs a condition and its negation (x and !x) never fires: such
            // product transitions and the states reachable only through them are not built.
            val newSpawn = envSpawns.flatMap { executeSpawn(it) }
                .filter { it.transitions.isNotEmpty() && satisfiable(it.transitions) }

            if (process.state !in calculateTransitions) {
                calculateTransitions[process.state] = mutableMapOf()
            }
            newSpawn.forEach {
                var orderIt = it
                if (orderIt.state.first.automaton.id.joinToString(",") > orderIt.state.second.automaton.id.joinToString(
                        ","
                    )
                ) {
                    orderIt = orderIt.copy(
                        state = CalculateStateWithEntries(
                            orderIt.state.second,
                            orderIt.state.first,
                            orderIt.state.enterEvents
                        )
                    )
                }
                if (calculateTransitions[process.state]?.contains(orderIt.state) != true) {
                    calculateTransitions[process.state]?.set(orderIt.state, mutableSetOf())
                }

                if (orderIt.transitions.isNotEmpty()) {
                    calculateTransitions[process.state]?.get(orderIt.state)?.add(orderIt.transitions)
                }
            }

            stack.addAll(newSpawn)
        }

        var id = 0
        val states = executions.associate {
            CalculateStateWithEntriesId(
                it.state.first.state.id,
                it.state.second.state.id,
                it.state.enterEvents.map { it2 -> it2.id }.toSet(),
            ) to State(
                name = "${it.state.first.state.name} * ${it.state.second.state.name}",
                id = id++,
                referenceId = listOf(),
                enterEventsId = it.state.enterEvents.map { it2 -> it2.id },
                nestedFsmIds = (
                        nestedFsmContribution(it.state.first, it.state.second) +
                                nestedFsmContribution(it.state.second, it.state.first)
                        ).distinct()
                    .filter { it2 ->
                        it2 !in it.state.first.automaton.id + it.state.second.automaton.id
                    },
                referencesUUID = it.state.first.state.referencesUUID + it.state.second.state.referencesUUID + it.state.first.state.uuid + it.state.second.state.uuid,
                nativeStateByAutomaton = it.state.first.state.nativeStateByAutomaton + it.state.second.state.nativeStateByAutomaton,
                nestedByAutomaton = it.state.first.state.nestedByAutomaton + it.state.second.state.nestedByAutomaton,
            )
        }

        val allEvents = (automaton1.events + automaton2.events + pendingEvents + syntheticConditions).distinct().filter {
            when (it) {
                is EnvironmentEventInput -> true
                is AutomationEventInput -> !(automaton1.id + automaton2.id).contains(it.automationId)
                is AutomationStateEventInput -> !(automaton1.id + automaton2.id).contains(it.automationId)
            }
        }
        val allEventsById = allEvents.associateBy { it.id }

        val transitions = calculateTransitions.flatMap {
            val fromKey = CalculateStateWithEntriesId(
                it.key.first.state.id,
                it.key.second.state.id,
                it.key.enterEvents.map { it2 -> it2.id }.toSet(),
            )
            val stateFrom = states[fromKey]!!
            it.value.flatMap { it2 ->
                val toKey = CalculateStateWithEntriesId(
                    it2.key.first.state.id,
                    it2.key.second.state.id,
                    it2.key.enterEvents.map { it3 -> it3.id }.toSet(),
                )
                val stateTo = states[toKey]!!

                it2.value.map { it3 ->
                    Transition(
                        fromStateId = stateFrom.id,
                        toStateId = stateTo.id,
                        eventId = it3[0].eventId,
                        inputIds = it3
                            .flatMap { it4 -> it4.inputIds }
                            .filter { it4 -> it4 in allEventsById },
                        enterEventsId = outputsOf(it3)
                            .filter { it4 -> it4 in allEventsById },
                        referencesUUID = it3.flatMap { it4 -> it4.referencesUUID + it4.uuid }
                    )
                }
            }
        }

        val product = Automaton(
            name = "${automaton1.name} x ${automaton2.name}",
            id = automaton1.id + automaton2.id,
            // the pair is stored in the order of the automaton ids (see the loop above)
            startStateId = states[
                if (automaton1.id.joinToString(",") > automaton2.id.joinToString(","))
                    CalculateStateWithEntriesId(calc.second.state.id, calc.first.state.id, calc.enterEvents.map { it.id }.toSet())
                else
                    CalculateStateWithEntriesId(calc.first.state.id, calc.second.state.id, calc.enterEvents.map { it.id }.toSet())
            ]!!.id,
            states = states.values.toList(),
            events = allEvents,
            transitions = transitions
        )
        return if (simplify) simplifyGuards(mergeRepeatedStates(product)) else product
    }
}

/**
 * One combination of states of the original automata may appear several times, once per set of outputs with which
 * it is entered. The outgoing transitions are the same, so such states are merged into one and the outputs on
 * entry are moved to the end of the incoming transitions (the simulator emits them in this order).
 */
fun mergeRepeatedStates(a: Automaton): Automaton {
    val groups = a.states.groupBy { Triple(it.nativeStateByAutomaton, it.nestedFsmIds, it.nestedByAutomaton) }
        .values.filter { it.size > 1 }
    if (groups.isEmpty()) return a
    val repOf = groups.flatMap { g -> g.map { it.id to g[0].id } }.toMap()
    val entry = groups.flatten().associate { it.id to it.enterEventsId }
    return a.copy(
        startStateId = repOf[a.startStateId] ?: a.startStateId,
        states = a.states.filter { (repOf[it.id] ?: it.id) == it.id }
            .map { if (it.id in repOf) it.copy(enterEventsId = listOf()) else it },
        transitions = a.transitions.filter { (repOf[it.fromStateId] ?: it.fromStateId) == it.fromStateId }.map { t ->
            val rep = repOf[t.toStateId] ?: return@map t
            t.copy(toStateId = rep, enterEventsId = t.enterEventsId + entry.getValue(t.toStateId))
        },
    )
}

/**
 * Multiplies the automata one by one in the given order: ((first * rest[0]) * rest[1]) * ...
 * The order matters: an automaton referenced by a guard must be multiplied no later than the
 * automaton with the guard, and a nested automaton must be multiplied after its parent.
 */
fun multiplyChain(first: Automaton, vararg rest: Automaton): Automaton =
    rest.fold(first) { acc, next -> Multiplier(acc, next).multiply() }
