import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Test

// Cases found on the diesel generator; each is a small system whose product used to differ from the system.
class NestedSemanticsTest {
    private fun aut(id: String, parent: String?, nested: List<String>, x: String?, out: String,
                    enter: Boolean = false, star: Boolean = false): String {
        val ev = mutableListOf(
            if (parent == null) """{"id":"e","kind":"env"}""" else """{"id":"e","kind":"from","automaton":"$parent"}""",
            """{"id":"$out","kind":"env"}""", """{"id":"${out}in","kind":"env"}""")
        val ns = nested.joinToString(",") { "\"$it\"" }
        if (x == null) return """{"id":"$id","name":"$id","start":0,"states":[{"id":0,"name":"s0","nested":[$ns]}],
            "events":[${ev.joinToString(",")}],"transitions":[{"from":0,"to":0,"event":"e","guard":[],"outputs":["$out"]}]}"""
        ev += """{"id":"$x","kind":"env"}"""; ev += """{"id":"!$x","kind":"env"}"""
        if (star) ev += """{"id":"*","kind":"from","automaton":"$parent"}"""
        val trig = if (star) "*" else "e"
        val en = if (enter) "\"${out}in\"" else ""
        return """{"id":"$id","name":"$id","start":0,"states":[{"id":0,"name":"a","nested":[$ns]},{"id":1,"name":"b","nested":[$ns],"enter":[$en]}],
            "events":[${ev.joinToString(",")}],"transitions":[{"from":0,"to":1,"event":"$trig","guard":["$x"],"outputs":["$out"]},
            {"from":1,"to":0,"event":"$trig","guard":["$x"],"outputs":["$out"]}]}"""
    }

    private fun system(vararg a: String) = systemFromJson("""{"name":"t","automata":[${a.joinToString(",")}]}""").automata

    private fun productOf(sys: List<Automaton>): Pair<List<String>, Automaton> {
        val prep = prepareForProduct(sys)
        val order = chooseOrder(prep, orderConstraints(prep))!!
        val byId = prep.associateBy { it.id.first() }
        return order to multiplyChain(byId.getValue(order[0]), *order.drop(1).map { byId.getValue(it) }.toTypedArray())
    }

    @Test
    fun `automata nested in a later sibling are multiplied before the earlier sibling`() {
        // P nests C and D (C listed first), D nests K: on e the system runs C, then K, D, then P
        val sys = system(aut("P", null, listOf("C", "D"), null, "zP"), aut("C", "P", listOf(), "x1", "zC"),
            aut("D", "P", listOf("K"), "x2", "zD"), aut("K", "D", listOf(), "x3", "zK"))
        val (order, p) = productOf(sys)
        assertEquals(listOf("P", "D", "K", "C"), order)
        assertTrue(checkEquivalence(sys, p))
    }

    @Test
    fun `actions on entering a state of a nested automaton are kept`() {
        val sys = system(aut("P", null, listOf("C"), null, "zP"), aut("C", "P", listOf(), "x1", "zC", enter = true))
        assertTrue(checkEquivalence(sys, productOf(sys).second))
    }

    @Test
    fun `any event of a nested automaton`() {
        val sys = system(aut("P", null, listOf("C", "D"), null, "zP"), aut("C", "P", listOf(), "x1", "zC", star = true),
            aut("D", "P", listOf(), "x2", "zD", star = true))
        assertTrue(checkEquivalence(sys, productOf(sys).second))
    }

    // Nine automata, four levels of nesting, "*" transitions, entry actions of nested automata and guards on the
    // states of automata multiplied later. Did not finish in 1.5 h before the guards were simplified.
    @Test
    fun `diesel generator`() {
        val sys = systemFromJson(java.io.File("benchmark/systems/diesel_generator.json").readText()).automata
        assertTrue(checkEquivalence(sys, productOf(sys).second))
    }

    @Test
    fun `a combination of states appears in the product once`() {
        for (name in listOf("diesel_generator", "game_incorrect")) {
            val sys = systemFromJson(java.io.File("benchmark/systems/$name.json").readText()).automata
            val p = productOf(sys).second
            assertEquals(p.states.size, p.states.map { it.nativeStateByAutomaton }.distinct().size)
        }
    }
}
