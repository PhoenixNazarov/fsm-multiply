import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Test

// simplifyGuards must not change which transition fires: the simulator takes the first one whose guard holds.
class GuardSimplifierTest {
    private fun automaton(vararg t: Triple<Int, List<String>, String>): Automaton {
        val b = AutomatonBuilder("A", listOf("A"))
            .state(0, "s0").state(1, "s1").state(2, "s2")
            .environmentEvent("e").environmentEvent("x").environmentEvent("!x")
            .environmentEvent("y").environmentEvent("!y").environmentEvent("z1").environmentEvent("z2")
        for ((to, guard, out) in t) b.transition(0, to, "e", guard, listOf(out))
        return b.build()
    }

    private fun guards(a: Automaton) = a.transitions.map { it.toStateId to it.inputIds.sorted() }

    @Test
    fun `x and !x with the same effect are glued`() {
        val a = simplifyGuards(automaton(Triple(1, listOf("x", "y"), "z1"), Triple(1, listOf("!x", "y"), "z1")))
        assertEquals(listOf(1 to listOf("y")), guards(a))
    }

    @Test
    fun `a narrower transition before a wider one with the same effect is removed`() {
        val a = simplifyGuards(automaton(Triple(1, listOf("x", "y"), "z1"), Triple(1, listOf("y"), "z1")))
        assertEquals(listOf(1 to listOf("y")), guards(a))
    }

    @Test
    fun `a transition after a wider one never fires and is removed`() {
        val a = simplifyGuards(automaton(Triple(2, listOf("y"), "z2"), Triple(1, listOf("x", "y"), "z1")))
        assertEquals(listOf(2 to listOf("y")), guards(a))
    }

    @Test
    fun `no gluing across a transition with another effect that may fire`() {
        // with !x and y the second transition fires first; gluing the first and the third into "y" would change that
        val a = simplifyGuards(automaton(
            Triple(1, listOf("x", "y"), "z1"), Triple(2, listOf("!x"), "z2"), Triple(1, listOf("!x", "y"), "z1"),
        ))
        assertEquals(listOf(1 to listOf("x", "y"), 2 to listOf("!x")), guards(a))
    }
}
