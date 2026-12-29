// Stage 1 of the approach: checks, before multiplication, whether the refined method
// can be applied to a system of automata, and chooses the multiplication order.
//
// Order requirements (each is a constraint "X enters the product before / not later than Y"):
//  1. Nesting: a nested automaton enters after its parent.
//  2. Addressed events: the sender of an addressed event enters not later than the
//     receiver. Two automata that send events to each other therefore form the first pair.
//  3. Guards between siblings: if a guard of a nested automaton refers to the state of an
//     automaton nested in the same state, the referenced automaton enters before it.
// Besides the order, two cases the method does not build are detected:
//  - callback: A addresses an event to B and B, reacting to it, addresses an event back to A;
//  - first reaction: a parent enters the state a nested automaton lives in by event e, and
//    the nested automaton has a reaction to e that is enabled there. The method does not
//    build that reaction (nesting is checked against the parent's state before the
//    transition), so the designer has to confirm that it is not needed.
//
// Automatic mode applies the method only if an order exists and none of the cases above
// is found. Manual mode additionally accepts first-reaction cases confirmed by the
// designer. A system without a suitable order or with a callback is rejected in both modes.

data class OrderConstraint(
    val first: String,
    val then: String,
    // true: `first` may also enter at the same step as `then` (only possible in the first pair)
    val sameStepAllowed: Boolean,
    val reason: String,
)

data class Callback(val a: String, val b: String, val eventToB: String, val eventToA: String)

data class FirstReaction(val parent: String, val state: String, val event: String, val nested: String)

data class ApplicabilityReport(
    val constraints: List<OrderConstraint>,
    val order: List<String>?,
    val callbacks: List<Callback>,
    val firstReactions: List<FirstReaction>,
    val lateGuards: List<LateGuard> = listOf(),
    /** Warnings: (automaton, event) such that a transition waits for an event nobody sends. */
    val neverSent: List<Pair<String, String>> = listOf(),
) {
    val automatic: Boolean get() = manual && firstReactions.isEmpty()
    val manual: Boolean get() = order != null && callbacks.isEmpty() && lateGuards.isEmpty()
}

/**
 * [sender] addresses [event] to [receiver]; later in the same step [reader] checks the state of [observed] ([receiver]
 * or an automaton nested in it). In the system the reader sees the new state, a product transition sees the old one.
 */
data class LateGuard(val sender: String, val event: String, val receiver: String, val reader: String, val observed: String)

class InapplicableException(message: String) : IllegalStateException(message)

private fun Automaton.key() = id.first()

private fun Automaton.outputIds(t: Transition): List<String> =
    t.enterEventsId + getState(t.toStateId).enterEventsId

/** Addressed events this automaton sends: event id -> receiver id. */
private fun Automaton.sentEvents(t: Transition): List<Pair<String, String>> =
    outputIds(t).mapNotNull { id -> (events.find { it.id == id } as? AutomationEventInput)?.let { id to it.automationId } }

fun orderConstraints(system: List<Automaton>): List<OrderConstraint> {
    val ids = system.map { it.key() }.toSet()
    val res = mutableListOf<OrderConstraint>()
    for (a in system) {
        // 1. nesting
        a.states.forEach { s ->
            s.nestedFsmIds.filter { it in ids }.forEach {
                res += OrderConstraint(a.key(), it, false, "${it} вложен в состояние «${s.name}» автомата ${a.key()}")
            }
        }
        // 2. addressed events: `a` reacts to an event declared as coming from another automaton
        a.transitions.forEach { t ->
            val e = a.events.find { it.id == t.eventId } as? AutomationEventInput ?: return@forEach
            if (e.automationId in ids && e.automationId != a.key())
                res += OrderConstraint(e.automationId, a.key(), true, "${e.automationId} адресует ${a.key()} событие ${e.id}")
        }
    }
    // 3. reaction order of automata nested in the same state. On an external event the automaton x listed earlier
    // reacts first together with everything nested in it, then y listed later with everything nested in it. In the
    // product the automaton multiplied later reacts first. So every automaton u of the part of x (x itself or
    // nested in it at any depth) is multiplied later than every automaton d of the part of y, if both react to a
    // common external event. The events are compared for u and d, not for x and y: x or y may not react itself.
    // Paths to d through x or u do not count: an automaton gets the event once, on the first visit.
    // This is condition Req3Ev of the proof in lean/FsmProduct (theorem product_equiv_ev).
    fun part(x: String, avoid: Set<String> = setOf()) = nestedPart(system, x, avoid)
    val external = system.flatMap { a -> a.events.filterIsInstance<EnvironmentEventInput>().map { it.id } }.toSet()
    val reacts = system.associate { a -> a.key() to a.transitions.map { it.eventId }.filter { it in external || it == "*" }.toSet() }
    for (p in system) for (s in p.states) {
        val siblings = s.nestedFsmIds.filter { it in ids }.distinct()
        for (i in siblings.indices) for (j in i + 1 until siblings.size) for (u in part(siblings[i])) {
            for (d in part(siblings[j], setOf(siblings[i], u))) {
                val common = reacts.getValue(u) intersect reacts.getValue(d)
                if (common.isEmpty()) continue
                val where = listOfNotNull(if (u != siblings[i]) "$u вложен в ${siblings[i]}" else null,
                    if (d != siblings[j]) "$d вложен в ${siblings[j]}" else null)
                res += OrderConstraint(d, u, false, "${siblings[i]} и ${siblings[j]} вложены в состояние «${s.name}» " +
                    "автомата ${p.key()}; на общее событие ${common.sorted().joinToString()} $u реагирует раньше, чем $d" +
                    (if (where.isEmpty()) "" else " (${where.joinToString("; ")})"))
            }
        }
    }
    return res.distinct()
}

/** Positions 0 and 1 enter the product at the same step (the first pair). */
private fun step(position: Int) = maxOf(position, 1)

/** Whether a (possibly partial) order violates none of the constraints among the automata placed so far. */
fun satisfiesConstraints(order: List<String>, constraints: List<OrderConstraint>): Boolean = constraints.all { c ->
    val i = order.indexOf(c.first)
    val j = order.indexOf(c.then)
    if (i < 0 || j < 0) true
    else if (c.sameStepAllowed) step(i) <= step(j)
    else i < j
}

/** An order satisfying all constraints, preferring the given order of the system; null if none exists. */
fun chooseOrder(system: List<Automaton>, constraints: List<OrderConstraint>): List<String>? {
    val ids = system.map { it.key() }
    fun extend(order: List<String>): List<String>? {
        if (order.size == ids.size) return order
        for (next in ids) {
            if (next in order) continue
            val candidate = order + next
            if (!satisfiesConstraints(candidate, constraints)) continue
            extend(candidate)?.let { return it }
        }
        return null
    }
    return extend(listOf())
}

fun findCallbacks(system: List<Automaton>): List<Callback> {
    val byId = system.associateBy { it.key() }
    val res = mutableListOf<Callback>()
    for (a in system) for (t in a.transitions) for ((e, b) in a.sentEvents(t)) {
        val bAut = byId[b] ?: continue
        bAut.transitions.filter { it.eventId == e }.forEach { tb ->
            bAut.sentEvents(tb).filter { it.second == a.key() }.forEach { (back, _) ->
                res += Callback(a.key(), b, e, back)
            }
        }
        // a is nested in b: the event a sends to b comes back to a with the nested delivery, and a answers it to b
        if (a.key() in nestedPart(system, b)) a.transitions.filter { it.eventId == e }.forEach { ta ->
            a.sentEvents(ta).filter { it.second == b }.forEach { (back, _) -> res += Callback(a.key(), b, e, back) }
        }
    }
    return res.distinct()
}

/** Uses the product built in the chosen order: the states of the original automata are known in every product state. */
fun findFirstReactions(system: List<Automaton>, product: Automaton): List<FirstReaction> {
    val byId = system.associateBy { it.key() }
    val res = mutableListOf<FirstReaction>()
    for (t in product.transitions) {
        val from = product.getState(t.fromStateId).nativeStateByAutomaton
        val to = product.getState(t.toStateId).nativeStateByAutomaton
        for (p in system) {
            val before = from[p.key()] ?: continue
            val after = to[p.key()] ?: continue
            if (before == after) continue
            val target = p.getState(after)
            for (c in target.nestedFsmIds) {
                if (c in p.getState(before).nestedFsmIds) continue // already active before the transition
                val ca = byId[c] ?: continue
                val cState = from[c] ?: continue
                val enabled = ca.transitions.filter { it.fromStateId == cState && it.eventId == t.eventId }.any { ct ->
                    ct.inputIds.mapNotNull { id -> ca.events.find { it.id == id } as? AutomationStateEventInput }
                        .all { g -> (to[g.automationId] == g.stateId) == g.eq }
                }
                if (enabled) res += FirstReaction(p.key(), target.name, t.eventId, c)
            }
        }
    }
    return res.distinct()
}

/** The automata [x] and everything nested in it at any depth, without the automata of [avoid]. */
private fun nestedPart(system: List<Automaton>, x: String, avoid: Set<String> = setOf()): Set<String> {
    val byId = system.associateBy { it.key() }
    if (x in avoid || x !in byId) return setOf()
    val seen = linkedSetOf(x)
    val queue = ArrayDeque(listOf(x))
    while (queue.isNotEmpty()) byId.getValue(queue.removeFirst()).states.flatMap { it.nestedFsmIds }
        .filter { it in byId && it !in avoid }.forEach { if (seen.add(it)) queue += it }
    return seen
}

fun findLateGuards(system: List<Automaton>): List<LateGuard> {
    val ids = system.map { it.key() }.toSet()
    // reactsAfter: pairs (u, d) where d may react after u on one external event
    val after = mutableSetOf<Pair<String, String>>()
    for (p in system) for (s in p.states) {
        val siblings = s.nestedFsmIds.filter { it in ids }.distinct()
        siblings.forEach { x -> nestedPart(system, x).forEach { after += it to p.key() } }
        for (i in siblings.indices) for (j in i + 1 until siblings.size)
            for (u in nestedPart(system, siblings[i])) for (d in nestedPart(system, siblings[j], setOf(siblings[i], u))) after += u to d
    }
    val res = mutableListOf<LateGuard>()
    for (c in system) for (t in c.transitions) for ((e, x) in c.sentEvents(t)) if (x in ids) {
        val observed = nestedPart(system, x)
        for (d in system) if (d.key() != c.key() && (c.key() to d.key()) in after) for (td in d.transitions) {
            if (td.eventId != t.eventId) continue
            td.inputIds.mapNotNull { id -> d.events.find { it.id == id } as? AutomationStateEventInput }
                .filter { it.automationId in observed && it.automationId != d.key() }
                .forEach { res += LateGuard(c.key(), e, x, d.key(), it.automationId) }
        }
    }
    return res.distinct()
}

/** Transitions waiting for an event that is neither an environment event of any automaton nor sent by any of them. */
fun findNeverSentEvents(system: List<Automaton>): List<Pair<String, String>> {
    val external = system.flatMap { a -> a.events.filterIsInstance<EnvironmentEventInput>().map { it.id } }.toSet()
    val sent = system.flatMap { a -> a.transitions.flatMap { a.sentEvents(it) }.map { it.first } }.toSet()
    return system.flatMap { a -> a.transitions.map { it.eventId }.distinct().filter { it != "*" && it !in external && it !in sent }.map { a.key() to it } }
}

fun checkApplicability(system: List<Automaton>): ApplicabilityReport {
    val constraints = orderConstraints(system)
    val order = chooseOrder(system, constraints)
    val callbacks = findCallbacks(system)
    val firstReactions = if (order == null || callbacks.isNotEmpty()) listOf() else {
        val byId = system.associateBy { it.key() }
        val ordered = order.map { byId.getValue(it) }
        findFirstReactions(system, multiplyChain(ordered[0], *ordered.drop(1).toTypedArray()))
    }
    return ApplicabilityReport(constraints, order, callbacks, firstReactions, findLateGuards(system), findNeverSentEvents(system))
}

/**
 * Stage 1 followed by the multiplication. In automatic mode the system is rejected if any
 * check fails; in manual mode first-reaction cases listed in [confirmedFirstReactions] are accepted.
 */
fun multiplySystem(
    system: List<Automaton>,
    manual: Boolean = false,
    confirmedFirstReactions: List<FirstReaction> = listOf(),
): Automaton {
    val system = prepareForProduct(system)
    val r = checkApplicability(system)
    if (r.order == null) throw InapplicableException("no multiplication order satisfies the requirements: ${r.constraints}")
    if (r.callbacks.isNotEmpty()) throw InapplicableException("callback: ${r.callbacks}")
    if (r.lateGuards.isNotEmpty()) throw InapplicableException("a guard reads the state of a receiver after the event was sent: ${r.lateGuards}")
    val unconfirmed = if (manual) r.firstReactions - confirmedFirstReactions.toSet() else r.firstReactions
    if (unconfirmed.isNotEmpty()) throw InapplicableException("first reaction of a nested automaton is not built: $unconfirmed")
    val byId = system.associateBy { it.key() }
    val ordered = r.order.map { byId.getValue(it) }
    return multiplyChain(ordered[0], *ordered.drop(1).toTypedArray())
}
