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

    // Found by the Lean proof: requirement 3 compared the events of the siblings only.
    @Test
    fun `the reaction order counts for nested automata even if the sibling itself does not react`() {
        val quiet = { a: String -> a.replace("\"event\":\"e\"", "\"event\":\"f\"").replace("\"id\":\"e\"", "\"id\":\"f\"") }
        val p = aut("P", null, listOf("C", "D"), null, "zP").replace("\"events\":[", "\"events\":[{\"id\":\"f\",\"kind\":\"env\"},")
        // D does not react to e, K nested in D does
        val sys1 = system(p, quiet(aut("D", "P", listOf("K"), "x2", "zD")), aut("C", "P", listOf(), "x1", "zC"), aut("K", "D", listOf(), "x3", "zK"))
        // C does not react to e, K nested in C does
        val sys2 = system(p, quiet(aut("C", "P", listOf("K"), "x2", "zC")), aut("K", "C", listOf(), "x3", "zK"), aut("D", "P", listOf(), "x1", "zD"))
        for (sys in listOf(sys1, sys2)) assertTrue(checkEquivalence(sys, productOf(sys).second, iterations = 200, bruteForceDepth = 5))
    }

    // Found by the Lean proof: P nests C and D; C sends ex to X in the middle of the step.
    private fun sending(guard: String) = systemFromJson("""{"name":"t","automata":[
        {"id":"P","name":"P","start":0,"states":[{"id":0,"name":"a","nested":["C","D"]}],"events":[{"id":"e","kind":"env"},{"id":"zP","kind":"env"}],
         "transitions":[{"from":0,"to":0,"event":"e","outputs":["zP"]}]},
        {"id":"C","name":"C","start":0,"states":[{"id":0,"name":"a"}],"events":[{"id":"e","kind":"from","automaton":"P"},{"id":"ex","kind":"from","automaton":"X"},{"id":"zC","kind":"env"},{"id":"zC2","kind":"env"}],
         "transitions":[{"from":0,"to":0,"event":"e","outputs":["zC","ex","zC2"]}]},
        {"id":"D","name":"D","start":0,"states":[{"id":0,"name":"a"}],"events":[{"id":"e","kind":"from","automaton":"P"},{"id":"yX=1","kind":"state","automaton":"X","state":1},{"id":"zD","kind":"env"}],
         "transitions":[{"from":0,"to":0,"event":"e","guard":[$guard],"outputs":["zD"]}]},
        {"id":"X","name":"X","start":0,"states":[{"id":0,"name":"a","nested":["Y"]},{"id":1,"name":"b","nested":["Y"]}],"events":[{"id":"ex","kind":"from","automaton":"C"},{"id":"zX","kind":"env"}],
         "transitions":[{"from":0,"to":1,"event":"ex","outputs":["zX"]},{"from":1,"to":0,"event":"ex","outputs":["zX"]}]},
        {"id":"Y","name":"Y","start":0,"states":[{"id":0,"name":"a"}],"events":[{"id":"ex","kind":"from","automaton":"X"},{"id":"zY","kind":"env"}],
         "transitions":[{"from":0,"to":0,"event":"ex","outputs":["zY"]}]}]}""").automata

    @Test
    fun `outputs of a receiver stand at the place where the event is sent`() {
        val sys = sending("")
        val p = productOf(sys).second
        assertTrue(checkEquivalence(sys, p, iterations = 100, bruteForceDepth = 4))
        assertEquals(listOf("zC", "zX", "zY", "zC2", "zD", "zP"), p.transitions.first { it.eventId == "e" }.enterEventsId)
        assertTrue(checkApplicability(prepareForProduct(sys)).automatic)
    }

    @Test
    fun `a guard reading the receiver after the event was sent is rejected`() {
        val r = checkApplicability(prepareForProduct(sending("\"yX=1\"")))
        assertEquals(listOf(LateGuard("C", "ex", "X", "D", "X")), r.lateGuards)
        assertTrue(!r.manual)
    }

    @Test
    fun `events nobody sends are reported`() {
        val sys = system(aut("P", null, listOf("C"), null, "zP"), aut("C", "P", listOf(), "x1", "zC").replace("\"e\"", "\"lost\""))
        assertEquals(listOf("C" to "lost"), checkApplicability(sys).neverSent)
    }

    @Test
    fun `a callback through nesting is found`() {
        val sys = systemFromJson("""{"name":"t","automata":[
            {"id":"A","name":"A","start":0,"states":[{"id":0,"name":"a","nested":["B"]}],"events":[{"id":"e","kind":"env"},{"id":"f","kind":"from","automaton":"B"},{"id":"zA","kind":"env"}],
             "transitions":[{"from":0,"to":0,"event":"f","outputs":["zA"]}]},
            {"id":"B","name":"B","start":0,"states":[{"id":0,"name":"b"}],"events":[{"id":"e","kind":"from","automaton":"A"},{"id":"f","kind":"from","automaton":"A"}],
             "transitions":[{"from":0,"to":0,"event":"e","outputs":["f"]},{"from":0,"to":0,"event":"f","outputs":["f"]}]}]}""").automata
        assertEquals(listOf(Callback("B", "A", "f", "f")), findCallbacks(sys))
    }

    @Test
    fun `the product built at once is the same as the pairwise one`() {
        for ((name, size) in listOf("game" to 9, "game_jackpot" to 9, "unimod__plates__FlyingPlate" to 31, "unimod__la_redada__GameModel" to 40)) {
            val sys = systemFromJson(java.io.File("benchmark/systems/$name.json").readText()).automata
            val p = ReachableProduct(sys).build()
            assertEquals(size, p.states.size)
            val r = checkEquivalenceExact(sys, listOf(p))
            assertTrue(r.equivalent && r.complete)
        }
    }

    @Test
    fun `exact check finds a wrong product`() {
        val sys = systemFromJson(java.io.File("benchmark/systems/game_jackpot.json").readText()).automata
        val p = ReachableProduct(sys).build()
        for (k in p.transitions.indices) {
            val bad = p.copy(transitions = p.transitions.mapIndexed { i, t -> if (i == k) t.copy(enterEventsId = t.enterEventsId + "z01x") else t },
                events = p.events + EnvironmentEventInput("z01x"))
            assertTrue(!checkEquivalenceExact(sys, listOf(bad)).equivalent)
        }
    }

    private fun diesel(name: String) = systemFromJson(java.io.File("benchmark/diesel/$name.json").readText()).automata

    // The diesel generator as in the source, brought without a change of the behaviour to a smaller size.
    @Test
    fun `parts of the diesel generator`() {
        val sys = diesel("diesel_reduced")
        val r = multiplyByParts(sys, listOf("A7", "A0"))
        assertEquals(listOf(3, 80, 41), r.map { it.states.size })
        assertTrue(checkEquivalenceExact(sys, r, limitMs = 20_000).equivalent)
    }

    // The same with the button "stop" blocked at the moment an alarm starts.
    @Test
    fun `parts of the corrected diesel generator`() {
        val sys = diesel("diesel_corrected")
        val r = multiplyByParts(sys, listOf("A7", "A0"))
        assertEquals(listOf(3, 80, 16), r.map { it.states.size })
        assertTrue(checkEquivalenceExact(sys, r, limitMs = 20_000).equivalent)
    }

    @Test
    fun `the stop of the diesel generator is blocked only when an alarm starts`() {
        val sys = diesel("diesel_corrected")
        val ids = sys.map { it.id.first() }
        val (a0, a3) = listOf(ids.indexOf("A0"), ids.indexOf("A3"))
        var blocked = 0; var accepted = 0
        ReachableProduct(sys, ids).walk { c ->
            if (c.event == "e30" && c.from[a3] == 0 && c.from[a0] in 1..4 && c.fired.isNotEmpty()) {
                if (c.to[a3] == 0) { blocked++; assertTrue(c.to[a0] in listOf(6, 8)) } else { accepted++; assertEquals(5, c.to[a0]) }
            }
            // A3 is in the middle of a stop only while A0 performs it
            if (c.to[a3] != 0) assertEquals(5, c.to[a0])
        }
        assertTrue(blocked > 0 && accepted > 0)
    }

    @Test
    fun `the report on the size names the transitions corrected by hand in the slot machine`() {
        val sys = systemFromJson(java.io.File("benchmark/systems/game_incorrect.json").readText()).automata
        val text = Blowup(sys, sys.map { it.id.first() }).report()
        val part = text.substringAfter("засыпает не в начальном").substringBefore("пример:")
        assertTrue("A0: 2 «Игра» → 4" in part && "A0: 2 «Игра» → 0" in part)
        val d = diesel("diesel_corrected")
        assertTrue("Лишней памяти нет" in Blowup(d, partOf(d, "A0")).report())
    }

    private fun bench(name: String) = systemFromJson(java.io.File("benchmark/systems/$name.json").readText()).automata

    // Memory of sleeping automata: the slot machine before the corrections has it, and it changes the behaviour.
    @Test
    fun `memory of a sleeping automaton is found with an input sequence that shows it`() {
        val bad = Findings(bench("game_incorrect"))
        assertEquals(listOf(52, 22, 35), listOf(bad.reachable, bad.withoutMemory, bad.minimal))
        assertEquals(listOf("A2"), bad.memory.filter { it.observable }.map { it.automaton })
        assertTrue("Различие:" in bad.memory[0].witness!!)
        assertEquals(2, bad.traps.size)
        val good = Findings(bench("game"))
        assertEquals(listOf(9, 9, 9), listOf(good.reachable, good.withoutMemory, good.minimal))
        assertTrue(good.memory.isEmpty() && good.traps.isEmpty())
    }

    // P = K <= H when no automaton sleeps in different states; K <= H and M <= P always.
    @Test
    fun `sizes of the product obey the bounds`() {
        for (f in java.io.File("benchmark/systems").listFiles()!!.filter { it.name.endsWith(".json") }) {
            val x = Findings(systemFromJson(f.readText()).automata)
            assertTrue(x.complete, f.name)
            assertTrue(x.withoutMemory <= x.hierarchyBound && x.withoutMemory <= x.reachable && x.minimal <= x.reachable, f.name)
            if (x.memory.isEmpty()) assertEquals(x.reachable, x.withoutMemory, f.name)
            if (x.memory.none { it.observable }) assertTrue(x.minimal <= x.withoutMemory, f.name)
        }
    }

    @Test
    fun `the stop of the diesel generator at the moment of an alarm is found without a hint`() {
        val before = diesel("diesel_reduced"); val after = diesel("diesel_corrected")
        val a = Findings(before, partOf(before, "A0")); val b = Findings(after, partOf(after, "A0"))
        assertEquals(listOf("A3"), a.memory.filter { it.observable }.map { it.automaton })
        assertEquals(listOf(41, 24, 41), listOf(a.reachable, a.withoutMemory, a.minimal))
        assertTrue(b.memory.isEmpty())
        assertEquals(listOf(16, 16, 16), listOf(b.reachable, b.withoutMemory, b.minimal))
    }

    // A child that is initialised on every entry: its memory is there, but it never changes the behaviour.
    @Test
    fun `memory that never changes the behaviour is called harmless`() {
        val sys = systemFromJson("""{"name":"t","automata":[
          {"id":"P","name":"P","start":0,"states":[{"id":0,"name":"off"},{"id":1,"name":"on","nested":["C"]}],
           "events":[{"id":"go","kind":"env"},{"id":"tick","kind":"env"},{"id":"init","kind":"from","automaton":"C"}],
           "transitions":[{"from":0,"to":1,"event":"go","outputs":["init"]},{"from":1,"to":0,"event":"go"}]},
          {"id":"C","name":"C","start":0,"states":[{"id":0,"name":"a"},{"id":1,"name":"b"}],
           "events":[{"id":"tick","kind":"from","automaton":"P"},{"id":"init","kind":"from","automaton":"P"},{"id":"z","kind":"env"}],
           "transitions":[{"from":0,"to":1,"event":"tick","outputs":["z"]},{"from":1,"to":0,"event":"init"},{"from":0,"to":0,"event":"init"}]}]}""").automata
        val f = Findings(sys)
        assertEquals(listOf(4, 3, 3), listOf(f.reachable, f.withoutMemory, f.minimal))
        assertEquals(listOf(false), f.memory.map { it.observable })
        // without the initialisation the same memory is seen
        val g = Findings(sys.map { a -> if (a.id.first() == "P") a.copy(transitions = a.transitions.map { it.copy(enterEventsId = listOf()) }) else a })
        assertEquals(listOf(true), g.memory.map { it.observable })
    }
}
