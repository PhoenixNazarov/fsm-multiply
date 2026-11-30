import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Disabled
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.assertThrows

// Whole systems: the product must behave like the original system of automata
// (checkEquivalence: all input sequences up to length 20 and 1000 random ones of length 100).
class SystemsTest {
    @Test
    fun `game of the previous work`() {
        val system = listOf(Game.buildA0(), Game.buildA1(), Game.buildA2())
        val product = multiplyChain(system[0], *system.drop(1).toTypedArray())
        assertTrue(checkEquivalence(system, product))
    }

    // The corrections of the previous work removed deadlocks; the uncorrected system is still
    // multiplied correctly.
    @Test
    fun `game before corrections`() {
        val system = listOf(GameIncorrect.buildA0(), GameIncorrect.buildA1(), GameIncorrect.buildA2())
        val product = multiplyChain(system[0], *system.drop(1).toTypedArray())
        assertTrue(checkEquivalence(system, product))
    }

    @Test
    fun `game with jackpot - all nesting cases`() {
        val system = listOf(
            GameJackpot.buildA0(), GameJackpot.buildA1(), GameJackpot.buildA2(),
            GameJackpot.buildA3(), GameJackpot.buildA4(),
        )
        val product = multiplyChain(system[0], *system.drop(1).toTypedArray())
        assertEquals(9, product.states.size)
        assertEquals(25, product.transitions.size)
        assertTrue(checkEquivalence(system, product))
    }

    @Test
    fun `nested automaton multiplied before its parent is rejected`() {
        assertThrows<Throwable> {
            multiplyChain(
                GameJackpot.buildA0(), GameJackpot.buildA1(), GameJackpot.buildA2(),
                GameJackpot.buildA4(), GameJackpot.buildA3(),
            )
        }
    }

    @Disabled("Slow: the product grows to hundreds of states (283 after A0) and the run takes over 20 minutes")
    @Test
    fun `diesel generator - four levels of nesting`() {
        val system = listOf(
            DieselGenerator.buildA20(), DieselGenerator.buildA7(), DieselGenerator.buildA71(),
            DieselGenerator.buildA72(), DieselGenerator.buildA0(), DieselGenerator.buildA1(),
            DieselGenerator.buildA15(), DieselGenerator.buildA3(), DieselGenerator.buildA8(),
        )
        val product = multiplyChain(system[0], *system.drop(1).toTypedArray())
        assertTrue(checkEquivalence(system, product))
    }
}
