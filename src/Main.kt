import java.text.SimpleDateFormat
import java.util.*


abstract class Input(
    open val id: String,
    open val description: String? = null,

    open val uuid: UUID = UUID.randomUUID(),
)

sealed class EventInput(
    override val id: String,
    override val description: String? = null,
) : Input(
    id = id, description = description
)

data class EnvironmentEventInput(
    override val id: String,
    override val description: String? = null,
) : EventInput(id, description)

data class AutomationEventInput(
    override val id: String,
    override val description: String? = null,
    val automationId: String,
    // Set only on a pending delivery created by the multiplier: event
    // `nestedEventId`, already delivered to a parent, still has to reach
    // `automationId`, nested in the parent's state but not yet multiplied in.
    val nestedEventId: String? = null,
) : EventInput(id, description)

data class AutomationStateEventInput(
    override val id: String,
    override val description: String? = null,
    val automationId: String,
    val stateId: Int,
    val eq: Boolean = true
) : EventInput(id, description)


data class State(
    val name: String,
    val id: Int,
    val referenceId: List<Int> = listOf(id),

    val enterEventsId: List<String> = listOf(),
    val nestedFsmIds: List<String> = listOf(),

    val uuid: UUID = UUID.randomUUID(),
    val referencesUUID: List<UUID> = listOf(),

    // Maps each ORIGINAL (leaf) automaton id that has ever been folded into this
    // state to that automaton's own native state id at this point. `id` above is
    // only meaningful within the automaton this exact State belongs to - once two
    // automata are multiplied together, the result gets a fresh, unrelated
    // numbering, so `id` can no longer answer "what state is automaton X in" for
    // any X that was folded in earlier. This map is what AutomationStateEventInput
    // guards should consult instead: it survives every multiplication step.
    val nativeStateByAutomaton: Map<String, Int> = mapOf(),
    // Same idea for nesting: each original automaton id -> the automata nested
    // in that automaton's own native state, so a composite state can still say
    // what is nested in one particular automaton.
    val nestedByAutomaton: Map<String, List<String>> = mapOf(),
)

data class Transition(
    val fromStateId: Int,
    val toStateId: Int,

    val eventId: String,
    val inputIds: List<String> = listOf(),

    val enterEventsId: List<String> = listOf(),

    val uuid: UUID = UUID.randomUUID(),
    val referencesUUID: List<UUID> = listOf(),
)


data class Automaton(
    val name: String,
    val id: List<String>,
    val startStateId: Int,
    val states: List<State>,
    val transitions: List<Transition>,
    val events: List<EventInput>,
) {
    // The automaton is immutable. It is part of the keys of the multiplier's state maps, and the generated hash
    // went through every transition on each lookup (most of the multiplication time for large products), so the
    // hash is computed once. Lookups by state use indexes built once as well.
    @Transient
    private var hash = 0
    override fun hashCode(): Int {
        if (hash == 0) hash = java.util.Objects.hash(name, id, startStateId, states, transitions, events)
        return hash
    }
    private val stateById by lazy { states.associateBy { it.id } }
    private val transitionsFrom by lazy { transitions.groupBy { it.fromStateId } }

    fun getState(id: Int) = stateById[id] ?: error("no state $id in $name")
    val startState get() = getState(startStateId)

    fun getTransitionFromState(id: Int) = transitionsFrom[id] ?: listOf()
    fun getTransitionFromState(state: State) = getTransitionFromState(state.id)

    fun nextState(stateId: Int, eventId: String) =
        getTransitionFromState(stateId).find { it.eventId == eventId }?.toStateId?.let { getState(it) }

    fun getEvent(inputId: String) = events.first { it.id == inputId }
    fun getEvents(inputIds: List<String>): List<EventInput> {
        val map = events.associateBy { it.id }
        return inputIds.mapNotNull { map[it] }
    }

    private val idStr get() = id.joinToString("")

    // showSource=true prefixes an AutomationEventInput with its source
    // automaton ("A0(e05)") - useful for outputs/relays, where naming the
    // destination clarifies who actually consumes the event. For a
    // transition's own triggering condition (the input side), the source is
    // just noise - the diagram already shows this automaton nested inside
    // that source, so showSource=false there prints the bare event id.
    fun formatEvents(inputIds: List<String>, showSource: Boolean = true): String {
        val events = getEvents(inputIds).joinToString(
            ","
        ) {
            when (it) {
                is AutomationEventInput -> if (showSource) "${it.automationId}(${it.id})" else it.id
                else -> it.id
            }
        }
        return events
    }

    fun toUML(others: List<Automaton> = listOf()): String {
        val othersById = others.flatMap { sib -> sib.id.map { id -> id to sib } }.toMap()

        var res = "state \"«$name» ($idStr)\" as $idStr {\n"
        res += "    [*] --> $idStr${startState.id}\n"

        states.forEach {
            val events = formatEvents(it.enterEventsId)
            val label = if (events.isEmpty()) "" else "<size:14>$events"
            res += "    state \"${it.name}\" as ${idStr}${it.id} : $label\n"
        }

        // Diagram rule: a nested box lists only the events the nested automaton
        // receives through nesting semantics while the parent is in THIS state,
        // restricted by its own guards on the parent's state (A4 nested in both
        // "Игра" and "Выдача жетона" shows e01 only in the first, e06 only in the
        // second). Addressed events are never listed in the box - they are
        // already shown on the parent's transition or state as A(e). A box with
        // no such events shows a dash.
        val relayedGlobally = getEvents(
            (states.flatMap { it.enterEventsId } + transitions.flatMap { it.enterEventsId }).distinct()
        )
            .filterIsInstance<AutomationEventInput>()
            .groupBy({ it.automationId }, { it.id })
            .mapValues { it.value.toSet() }

        fun guardsAllow(sibling: Automaton, eventId: String, state: State) =
            sibling.transitions.filter { it.eventId == eventId }.any { t ->
                t.inputIds.mapNotNull { id -> sibling.events.find { it.id == id } }
                    .filterIsInstance<AutomationStateEventInput>()
                    .filter { it.automationId in this.id }
                    .all { (it.stateId == state.id) == it.eq }
            }

        var nestedCounter = 0
        states.forEach { state ->
            if (state.nestedFsmIds.isEmpty()) return@forEach
            res += "    state \"${state.name}\" as ${idStr}${state.id} {\n"
            state.nestedFsmIds.forEach nestedLoop@{ nestedId ->
                val sibling = othersById[nestedId] ?: return@nestedLoop
                val siblingInputIds = sibling.ownInputIds()
                val relayedToNested = relayedGlobally[nestedId] ?: emptySet()
                val events = sibling.events
                    .filterIsInstance<AutomationEventInput>()
                    .filter {
                        it.automationId in this.id && it.id in siblingInputIds &&
                            it.id !in relayedToNested && guardsAllow(sibling, it.id, state)
                    }
                    .map { it.id }
                val label = if (events.isEmpty()) "—" else "<i>${events.joinToString(", ")}"
                nestedCounter++
                res += "        state \"<size:12>$nestedId\" as F$nestedCounter : <size:12>$label\n"
            }
            res += "    }\n"
        }

        transitions.forEach {
            res += "    ${idStr}${getState(it.fromStateId).id} --> ${idStr}${getState(it.toStateId).id} : <u>${
                formatEvents(listOf(it.eventId), showSource = false)
            }${if (it.inputIds.isNotEmpty()) " & " else ""}${
                it.inputIds.joinToString(
                    " & "
                )
            }\\n${
                if (it.enterEventsId.isNotEmpty())
                    formatEvents(it.enterEventsId) else '~'
            }\n"
        }
        res += "}"
        return res
    }

    fun toPins(): String {
        val inputEvents = (transitions.map { it.eventId } + transitions.flatMap { it.inputIds }).toSet()
        val outputEvents = (transitions.flatMap { it.enterEventsId } + states.flatMap { it.enterEventsId }).toSet()

        var res = "Описание входов и выходов для \"«$name» ($idStr)"

        res += "\n\tВходы:"
        val groupEvents = events.filter { it.id in inputEvents }.sortedBy { it.id }.groupBy {
            when (it) {
                is EnvironmentEventInput -> "Среда"
                is AutomationEventInput -> it.automationId
                is AutomationStateEventInput -> it.automationId
            }
        }

        groupEvents.map {
            res += "\n\t\t${it.key}:"
            it.value.forEach { it2 ->
                res += "\n\t\t\t${it2.id}, ${it2.description}"
            }
        }

        res += "\n\tВыходы:"
        val groupOuterEvents = events.filter { it.id in outputEvents }.sortedBy { it.id }.groupBy {
            when (it) {
                is EnvironmentEventInput -> "Среда"
                is AutomationEventInput -> it.automationId
                is AutomationStateEventInput -> it.automationId
            }
        }

        groupOuterEvents.map {
            res += "\n\t\t${it.key}:"
            it.value.forEach { it2 ->
                res += "\n\t\t\t${it2.id}, ${it2.description}"
            }
        }

        return res
    }

    private fun ownInputIds(): Set<String> =
        (transitions.map { it.eventId } + transitions.flatMap { it.inputIds }).toSet()
}

class AutomatonBuilder(
    private val name: String,
    private val id: List<String>,
    private var startStateId: Int? = 0
) {
    private val states = mutableListOf<State>()
    private val transitions = mutableListOf<Transition>()
    private val events = mutableListOf<EventInput>()

    fun startState(stateId: Int) = apply {
        this.startStateId = stateId
    }

    private fun checkEventsId(eventsId: List<String>) {
        val eventsIds = events.map { it.id }.toSet()
        eventsId.forEach {
            if (it !in eventsIds) {
                error("Event with id=$it not exist")
            }
        }
    }

    fun state(id: Int, name: String, enterEventsId: List<String> = listOf(), nestedFsmIds: List<String> = listOf()) =
        apply {
            if (states.any { it.id == id }) {
                error("State already exist with $id")
            }
            checkEventsId(enterEventsId)
            states += State(
                name = name, id = id, enterEventsId = enterEventsId, nestedFsmIds = nestedFsmIds,
                nativeStateByAutomaton = this.id.associateWith { id },
                nestedByAutomaton = this.id.associateWith { nestedFsmIds },
            )
        }

    fun transition(
        fromStateId: Int,
        toStateId: Int,
        eventId: String,
        inputIds: List<String> = listOf(),
        enterEventsId: List<String> = listOf()
    ) = apply {
        if (!states.any { it.id == fromStateId }) {
            error("State not exist with $id")
        }
        if (!states.any { it.id == toStateId }) {
            error("State not exist with $id")
        }
        if (!events.any { it.id == eventId }) {
            error("Event not exist with $id for")
        }
        checkEventsId(enterEventsId)
        transitions += Transition(fromStateId, toStateId, eventId, inputIds, enterEventsId)
    }

    fun environmentEvent(id: String, description: String? = null) = apply {
        if (events.any { it.id == id }) {
            error("Event already exist with $id")
        }
        events += EnvironmentEventInput(id, description)
    }

    fun automationEvent(id: String, automationId: String, description: String? = null) = apply {
        if (events.any { it.id == id }) {
            error("Event already exist with $id")
        }
        events += AutomationEventInput(id, description, automationId)
    }

    fun automationStateEvent(
        id: String,
        automationId: String,
        description: String? = null,
        stateId: Int,
        eq: Boolean = true
    ) = apply {
        if (events.any { it.id == id }) {
            error("Event already exist with $id")
        }
        events += AutomationStateEventInput(id, description, automationId, stateId, eq)
    }

    fun build(): Automaton {
        val startId = startStateId
            ?: error("Start state ID must be defined using startState()")
        return Automaton(
            name = name,
            id = id,
            startStateId = startId,
            states = states,
            transitions = transitions,
            events = events,
        )
    }
}


data class CalculateAutomaton(
    val automaton: Automaton,
    val state: State,
) {
    fun getSpawn(other: CalculateAutomaton): List<CalculateAutomatonSpawn2> {
        val preTransitions = automaton
            .getTransitionFromState(state)
            .map {
                try {
                    automaton.getEvent(it.eventId)
                } catch (e: Exception) {
                    EnvironmentEventInput(it.eventId, "jfox")
                }
            }
            .distinct()
        // AutomationEventInput is never naively/independently explorable - it is,
        // by definition, an event this automaton only makes sense reacting to
        // once genuinely nested under its declared source (checked below, via
        // nestedTransition). Previously this only excluded it when the source
        // happened to already be `other` - meaning if the source hadn't been
        // multiplied in yet (an atomic automaton folded before its own
        // declared parent), the event was wrongly treated as independently
        // reachable from anywhere, regardless of nesting. That made
        // multiplication order-dependent beyond what genuine nesting
        // requires: a nested automaton had to be multiplied strictly after
        // its parent, or its own events leaked everywhere. Excluding it
        // unconditionally removes that constraint - if the source is absent,
        // the event produces no candidate at all here (nor via
        // nestedTransition, which also requires nestedFsmIds membership),
        // so the automaton simply doesn't react yet, exactly like it
        // shouldn't.
        val transitions = preTransitions
            .filter {
                when (it) {
                    is EnvironmentEventInput -> true
                    is AutomationEventInput -> false
                    is AutomationStateEventInput -> false
                }
            }
        // Being nested is necessary but not sufficient: nesting only licenses this
        // automaton to PARTICIPATE in an event that genuinely, independently
        // arises somewhere else (the way A2 and A3 both sit in on A0's real "e05").
        // It must not let a purely relay-only label (declared as AutomationEventInput
        // on every side, never anyone's own EnvironmentEventInput) be explored as a
        // standalone trigger just because this automaton happens to react to that
        // literal id and happens to be nested here. Without this check, a transition
        // like A3's own exit relaying "e40" to a nested A4 would ALSO show up as a
        // free-floating A4-only self-loop (A4 reacting to "e40" alone, with no
        // counterpart from A3), because nothing here previously asked "does this
        // event actually originate anywhere" - it only asked "is this automaton
        // nested".
        //
        // A genuine declaration, not reachability from the current state: an
        // EnvironmentEventInput is a standing fact about the system ("this stimulus
        // can occur"), not something tied to any one state, and it is never dropped
        // from a composite's own event registry once folded in (see the `allEvents`
        // filter in Multiplier.multiply - only Automation*EventInput entries are
        // ever excluded). Checking reachability from the current state instead would
        // wrongly reject a genuine event whenever the real source automaton simply
        // has no transition of its own declared from that particular state (e.g. a
        // repeated press that the source ignores but a nested sibling still reacts to).
        fun genuinelyArisesFrom(other: CalculateAutomaton, eventId: String): Boolean =
            other.automaton.events.any { it.id == eventId && it is EnvironmentEventInput }
        val nestedTransition = preTransitions
            .filter {
                when (it) {
                    is AutomationEventInput ->
                        automaton.id.any { it2 -> it2 in other.state.nestedFsmIds } &&
                            genuinelyArisesFrom(other, it.id)
                    else -> false
                }
            }
        return transitions.map {
            CalculateAutomatonSpawn2(
                handleCalculateAutomaton = this,
                subCalculateAutomaton = other,
                event = it,
            )
        } + nestedTransition.map {
            CalculateAutomatonSpawn2(
                handleCalculateAutomaton = other,
                subCalculateAutomaton = this,
                event = it,
            )
        }
    }

    fun getEvent(inputId: String) = automaton.getEvent(inputId)
    fun getEvents(inputIds: List<String>) = automaton.getEvents(inputIds)
}

data class CalculateAutomatonSpawn2(
    val handleCalculateAutomaton: CalculateAutomaton,
    val subCalculateAutomaton: CalculateAutomaton,
    val event: EventInput,
) {
    fun makeSubSpawns() = handleCalculateAutomaton.automaton.transitions
        .filter { it.fromStateId == handleCalculateAutomaton.state.id }
        .let { list ->
            val exactMatch = list.filter { it.eventId == event.id }
            exactMatch.ifEmpty { list.filter { it.eventId == "*" } }
        }
        .filter {
            handleCalculateAutomaton.getEvents(it.inputIds).all { it2 ->
                when (it2) {
                    is EnvironmentEventInput -> true
                    is AutomationEventInput -> it2.automationId !in subCalculateAutomaton.automaton.id + handleCalculateAutomaton.automaton.id

                    is AutomationStateEventInput -> {
                        if (it2.automationId !in subCalculateAutomaton.automaton.id) {
                            return@all true
                        }
                        // subCalculateAutomaton.state.id is only that automaton's OWN id
                        // while it is still native (unmerged). Once it has already been
                        // folded into a bigger composite by an earlier multiplication
                        // step, its `id` is a fresh, unrelated number - nativeStateByAutomaton
                        // is what actually survives across every step.
                        val actualStateId = subCalculateAutomaton.state.nativeStateByAutomaton[it2.automationId]
                            ?: subCalculateAutomaton.state.id
                        if (it2.eq) {
                            actualStateId == it2.stateId
                        } else {
                            actualStateId != it2.stateId
                        }
                    }
                }
            }
        }.map {
            CalculateAutomatonSubSpawn(
                first = handleCalculateAutomaton,
                second = subCalculateAutomaton,
                state = handleCalculateAutomaton.automaton.getState(it.toStateId),
                transition = it,
            )
        }.toMutableList()
}

data class CalculateAutomatonSubSpawn(
    val first: CalculateAutomaton,
    val second: CalculateAutomaton,
    val transition: Transition,
    val state: State,
    val transitions: MutableList<Transition> = mutableListOf(transition),
    val stateEvents: Set<EventInput> = setOf()
)

data class CalculateStateWithEntries(
    val first: CalculateAutomaton,
    val second: CalculateAutomaton,
    val enterEvents: Set<EventInput> = setOf()
)

fun filterEvent(first: CalculateAutomaton, second: CalculateAutomaton, enterEvent: EventInput) = when (enterEvent) {
    is EnvironmentEventInput -> true
    is AutomationEventInput -> enterEvent.automationId !in first.automaton.id + second.automaton.id
    is AutomationStateEventInput -> enterEvent.automationId !in first.automaton.id + second.automaton.id
}

fun createCalculateStateWithEntries(
    first: CalculateAutomaton,
    second: CalculateAutomaton,
    enterEvents: Set<EventInput>
) = CalculateStateWithEntries(
    first, second, enterEvents.filter { filterEvent(first, second, it) }.toSet()
)

data class CalculateStateWithEntriesId(
    val first: Int,
    val second: Int,
    val enterEventsId: Set<String> = setOf(),
    val nestedFsmId: String? = null
)

data class CalculateAutomatonExecution(
    val state: CalculateStateWithEntries,
    val transitions: List<Transition> = listOf(),
)

fun formatPair(calculateAutomaton1: CalculateAutomaton, calculateAutomaton2: CalculateAutomaton): String {
    val automaton1 = calculateAutomaton1.automaton
    val state1 = calculateAutomaton1.state
    val automaton2 = calculateAutomaton2.automaton
    val state2 = calculateAutomaton2.state
    return "${automaton1.id} (${state1.name} ${state1.id}) - ${automaton2.id} (${state2.name} ${state2.id})"
}


val sdf = SimpleDateFormat("dd.MM.yyyy hh:mm:ss")


fun printLog(input: String) {
    val currentDate = sdf.format(Date())
    println("$currentDate:")
    println(input)
    println()
}

fun simulate(automaton: Automaton, eventIds: List<String>) {
    var currentState = automaton.startState
    for (id in eventIds) {
        val event = automaton.getEvent(id)
        printLog("Автомат ${automaton.id} \"${automaton.name}\" запущен в состоянии \"${currentState.name}\" с событием ${event.id} \"${event.description}\"")
        val nextState = automaton.nextState(currentState.id, event.id)
        if (nextState != null) {
            printLog("Автомат ${automaton.id} \"${automaton.name}\" перешел из состояния \"${currentState.name}\" в состояние \"${nextState.name}\"")

            currentState = nextState
        }
//        else {
//            printLog("Автомат ${automaton.id} \"${automaton.name}\" остался в состоянии \"${currentState.name}\"")
//        }
        printLog("Автомат ${automaton.id} \"${automaton.name}\" завершил обработку события ${event.id} \"${event.description}\" в состоянии \"${currentState.name}\"")
        println()
    }
}
