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
) {
    val automatic: Boolean get() = order != null && callbacks.isEmpty() && firstReactions.isEmpty()
    val manual: Boolean get() = order != null && callbacks.isEmpty()
}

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
    // 3. reaction order of automata nested in the same state: on a common event of the parent the automaton
    // listed earlier reacts first (with the automata nested in it), and a guard of the one listed later sees its
    // new state. In the product the automaton multiplied later reacts first, so the one listed earlier must be
    // multiplied later than the one listed later and than every automaton nested in it (at any depth): those
    // react after it in the system as well. A guard on the state of a sibling needs nothing else: it sees the
    // sibling's state as in the original system.
    fun descendants(x: String, seen: Set<String> = setOf(x)): Set<String> {
        val xa = system.firstOrNull { it.key() == x } ?: return setOf()
        val direct = xa.states.flatMap { it.nestedFsmIds }.filter { it in ids && it !in seen }.toSet()
        return direct + direct.flatMap { descendants(it, seen + direct) }
    }
    for (p in system) for (s in p.states) {
        val siblings = s.nestedFsmIds.filter { it in ids }
        fun fromParent(x: String): Set<String> {
            val xa = system.first { it.key() == x }
            val reacts = xa.transitions.map { it.eventId }.toSet()
            return xa.events.filterIsInstance<AutomationEventInput>()
                .filter { it.automationId == p.key() && it.id in reacts }.map { it.id }.toSet()
        }
        for (i in siblings.indices) for (j in i + 1 until siblings.size) {
            val common = fromParent(siblings[i]) intersect fromParent(siblings[j])
            if (common.isNotEmpty()) {
                val reason = "${siblings[i]} и ${siblings[j]} вложены в состояние «${s.name}» автомата ${p.key()} и " +
                    "реагируют на общее событие ${common.sorted().joinToString()}: ${siblings[i]} реагирует раньше"
                res += OrderConstraint(siblings[j], siblings[i], false, reason)
                for (d in descendants(siblings[j]) - siblings[i])
                    res += OrderConstraint(d, siblings[i], false, "$reason; $d вложен в ${siblings[j]}")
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

fun checkApplicability(system: List<Automaton>): ApplicabilityReport {
    val constraints = orderConstraints(system)
    val order = chooseOrder(system, constraints)
    val callbacks = findCallbacks(system)
    val firstReactions = if (order == null || callbacks.isNotEmpty()) listOf() else {
        val byId = system.associateBy { it.key() }
        val ordered = order.map { byId.getValue(it) }
        findFirstReactions(system, multiplyChain(ordered[0], *ordered.drop(1).toTypedArray()))
    }
    return ApplicabilityReport(constraints, order, callbacks, firstReactions)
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
    val unconfirmed = if (manual) r.firstReactions - confirmedFirstReactions.toSet() else r.firstReactions
    if (unconfirmed.isNotEmpty()) throw InapplicableException("first reaction of a nested automaton is not built: $unconfirmed")
    val byId = system.associateBy { it.key() }
    val ordered = r.order.map { byId.getValue(it) }
    return multiplyChain(ordered[0], *ordered.drop(1).toTypedArray())
}
