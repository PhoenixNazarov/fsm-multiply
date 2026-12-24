import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertFalse
import org.junit.jupiter.api.Assertions.assertNull
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.assertThrows

class ApplicabilityTest {
    private fun jackpot() = listOf(
        GameJackpot.buildA0(), GameJackpot.buildA1(), GameJackpot.buildA2(),
        GameJackpot.buildA3(), GameJackpot.buildA4(),
    )

    private fun <T> perms(l: List<T>): List<List<T>> =
        if (l.size <= 1) listOf(l) else l.flatMap { x -> perms(l - x).map { listOf(x) + it } }

    // Of all 120 orders only these two give a product equivalent to the system
    // (checked by multiplying in every order and comparing behaviour).
    @Test
    fun `requirements admit exactly the working orders of the jackpot game`() {
        val c = orderConstraints(jackpot())
        val admitted = perms(listOf("A0", "A1", "A2", "A3", "A4")).filter { satisfiesConstraints(it, c) }
        assertEquals(setOf(listOf("A0", "A1", "A2", "A3", "A4"), listOf("A1", "A0", "A2", "A3", "A4")), admitted.toSet())
    }

    @Test
    fun `requirements admit exactly the working orders of the game of the previous work`() {
        val c = orderConstraints(listOf(Game.buildA0(), Game.buildA1(), Game.buildA2()))
        val admitted = perms(listOf("A0", "A1", "A2")).filter { satisfiesConstraints(it, c) }
        assertEquals(setOf(listOf("A0", "A1", "A2"), listOf("A1", "A0", "A2")), admitted.toSet())
    }

    @Test
    fun `order is found from any input order`() {
        val s = jackpot()
        val r = checkApplicability(listOf(s[4], s[3], s[2], s[1], s[0]))
        assertTrue(r.order in setOf(listOf("A0", "A1", "A2", "A3", "A4"), listOf("A1", "A0", "A2", "A3", "A4")))
    }

    @Test
    fun `jackpot game - one first-reaction case, applicable only in manual mode`() {
        val r = checkApplicability(jackpot())
        assertEquals(listOf("A0", "A1", "A2", "A3", "A4"), r.order)
        assertTrue(r.callbacks.isEmpty())
        val expected = FirstReaction("A0", "Игра", "e01", "A4")
        assertEquals(listOf(expected), r.firstReactions)
        assertFalse(r.automatic)
        assertTrue(r.manual)
        assertThrows<InapplicableException> { multiplySystem(jackpot()) }
        val product = multiplySystem(jackpot(), manual = true, confirmedFirstReactions = listOf(expected))
        assertEquals(9, product.states.size)
        assertTrue(checkEquivalence(jackpot(), product))
    }

    @Test
    fun `game of the previous work is applicable automatically`() {
        val system = listOf(Game.buildA2(), Game.buildA1(), Game.buildA0())
        val r = checkApplicability(system)
        assertTrue(r.automatic)
        assertTrue(checkEquivalence(system, multiplySystem(system)))
    }

    @Test
    fun `callback is rejected in both modes`() {
        val a = AutomatonBuilder("A", listOf("A"))
            .environmentEvent("e1")
            .automationEvent("e2", "B")
            .automationEvent("e3", "B")
            .state(0, "A0")
            .state(1, "A1")
            .state(2, "A2")
            .transition(0, 1, "e1", enterEventsId = listOf("e2"))
            .transition(1, 2, "e3")
            .build()
        val b = AutomatonBuilder("B", listOf("B"))
            .automationEvent("e2", "A")
            .automationEvent("e3", "A")
            .state(0, "B0")
            .state(1, "B1")
            .transition(0, 1, "e2", enterEventsId = listOf("e3"))
            .build()
        val r = checkApplicability(listOf(a, b))
        assertEquals(listOf(Callback("A", "B", "e2", "e3")), r.callbacks)
        assertFalse(r.automatic)
        assertFalse(r.manual)
        assertThrows<InapplicableException> { multiplySystem(listOf(a, b), manual = true) }
    }

    // X switches on every e; Y reads the state of X on the same e.
    private fun toggler() = AutomatonBuilder("X", listOf("X"))
        .automationEvent("e", "P")
        .environmentEvent("zX")
        .state(0, "X0").state(1, "X1")
        .transition(0, 1, "e", enterEventsId = listOf("zX"))
        .transition(1, 0, "e", enterEventsId = listOf("zX"))
        .build()

    private fun reader() = AutomatonBuilder("Y", listOf("Y"))
        .automationEvent("e", "P")
        .automationStateEvent("x=1", "X", "X in 1", 1)
        .automationStateEvent("x!=1", "X", "X not in 1", 1, eq = false)
        .environmentEvent("zY1").environmentEvent("zY0")
        .state(0, "Y0")
        .transition(0, 0, "e", listOf("x=1"), listOf("zY1"))
        .transition(0, 0, "e", listOf("x!=1"), listOf("zY0"))
        .build()

    // X is listed before Y in the same state, so X reacts first and the guard of Y sees the new state of X.
    // In the product the automaton multiplied later reacts first: X must enter after Y.
    @Test
    fun `sibling listed earlier is multiplied later`() {
        val p = AutomatonBuilder("P", listOf("P"))
            .environmentEvent("e")
            .state(0, "S", nestedFsmIds = listOf("X", "Y"))
            .build()
        val system = listOf(p, toggler(), reader())
        val r = checkApplicability(system)
        assertEquals(listOf("P", "Y", "X"), r.order)
        assertTrue(checkEquivalence(system, multiplySystem(system)))
        assertFalse(checkEquivalence(system, multiplyChain(p, toggler(), reader())))
    }

    // The same two automata are listed in different orders in two states: no order fits both.
    @Test
    fun `no suitable order - siblings listed in different orders`() {
        val p = AutomatonBuilder("P", listOf("P"))
            .environmentEvent("e")
            .environmentEvent("f")
            .state(0, "S", nestedFsmIds = listOf("X", "Y"))
            .state(1, "T", nestedFsmIds = listOf("Y", "X"))
            .transition(0, 1, "f").transition(1, 0, "f")
            .build()
        val system = listOf(p, toggler(), reader())
        val r = checkApplicability(system)
        assertNull(r.order)
        assertFalse(r.manual)
        assertThrows<InapplicableException> { multiplySystem(system, manual = true) }
    }
}
