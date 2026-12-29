import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Test
import java.io.File

// The JSON format of benchmark/systems keeps a system unchanged: the jackpot game read back from JSON gives the
// same product as the code in tests/GameJackpot.kt.
class SystemJsonTest {
    @Test
    fun `jackpot game round trip through json`() {
        val built = listOf(
            GameJackpot.buildA0(), GameJackpot.buildA1(), GameJackpot.buildA2(),
            GameJackpot.buildA3(), GameJackpot.buildA4(),
        )
        val text = systemToJson("game_jackpot", mapOf(), built)
        val loaded = systemFromJson(text).automata
        assertEquals(text, systemToJson("game_jackpot", mapOf(), loaded))
        val product = multiplyChain(loaded[0], *loaded.drop(1).toTypedArray())
        assertEquals(9, product.states.size)
        assertEquals(25, product.transitions.size)
        assertTrue(checkEquivalence(loaded, product))
    }

    @Test
    fun `every benchmark system loads`() {
        val dir = listOf(File("benchmark/systems"), File("../benchmark/systems")).first { it.isDirectory }
        val files = dir.listFiles { f -> f.name.endsWith(".json") }!!
        assertTrue(files.size >= 20)
        for (f in files) assertTrue(systemFromJson(f.readText()).automata.isNotEmpty(), f.name)
    }
}
