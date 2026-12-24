// Benchmark runner.
//   export <dir>         write the systems of tests/ (Game, GameIncorrect, GameJackpot, DieselGenerator) as JSON
//   run <system.json>    stage 1 + step-by-step multiplication + first reactions + equivalence; one JSON line

import java.io.File

fun exportBuiltIn(dir: File) {
    dir.mkdirs()
    val src = mapOf("origin" to "this repository (tests/)")
    val systems = listOf(
        Triple("game", "Игровой автомат (предыдущая работа)", listOf(Game.buildA0(), Game.buildA1(), Game.buildA2())),
        Triple("game_incorrect", "Игровой автомат до корректировки",
            listOf(GameIncorrect.buildA0(), GameIncorrect.buildA1(), GameIncorrect.buildA2())),
        Triple("game_jackpot", "Игровой автомат с джекпотом", listOf(
            GameJackpot.buildA0(), GameJackpot.buildA1(), GameJackpot.buildA2(), GameJackpot.buildA3(),
            GameJackpot.buildA4())),
        Triple("diesel_generator", "Дизель-генератор (фрагмент)", listOf(
            DieselGenerator.buildA0(), DieselGenerator.buildA1(), DieselGenerator.buildA15(),
            DieselGenerator.buildA20(), DieselGenerator.buildA3(), DieselGenerator.buildA7(),
            DieselGenerator.buildA71(), DieselGenerator.buildA72(), DieselGenerator.buildA8())),
    )
    for ((file, name, automata) in systems) {
        File(dir, "$file.json").writeText(systemToJson(name, src, automata))
    }
}

private fun Automaton.key() = id.first()

fun nestingDepth(system: List<Automaton>): Int {
    val byId = system.associateBy { it.key() }
    fun depth(a: Automaton, seen: Set<String>): Int {
        val kids = a.states.flatMap { it.nestedFsmIds }.distinct().filter { it in byId && it !in seen }
        return if (kids.isEmpty()) 0 else 1 + kids.maxOf { depth(byId.getValue(it), seen + it) }
    }
    val nested = system.flatMap { a -> a.states.flatMap { it.nestedFsmIds } }.toSet()
    return system.filter { it.key() !in nested }.maxOfOrNull { depth(it, setOf(it.key())) } ?: 0
}

fun run(file: File): Map<String, Any?> {
    val spec = systemFromJson(file.readText())
    val original = spec.automata
    // the system is prepared for the multiplier ("*" and entry actions, see AnyEvent.kt); the product is checked
    // against the original system
    val system = prepareForProduct(original)
    val res = LinkedHashMap<String, Any?>()
    res["system"] = file.nameWithoutExtension
    res["automata"] = system.size
    res["states"] = original.sumOf { it.states.size }
    res["transitions"] = original.sumOf { it.transitions.size }
    res["nesting_links"] = system.sumOf { a -> a.states.sumOf { it.nestedFsmIds.size } }
    res["nesting_depth"] = nestingDepth(system)
    res["upper_bound"] = system.fold(1.0) { acc, a -> acc * a.states.size }
    val t0 = System.nanoTime()
    val constraints = orderConstraints(system)
    val order = chooseOrder(system, constraints)
    val callbacks = findCallbacks(system)
    res["order"] = order
    res["callbacks"] = callbacks.size
    if (order == null) {
        res["status"] = "no_order"
        res["constraints"] = constraints.map { "${it.first} < ${it.then}: ${it.reason}" }
        return res
    }
    val byId = system.associateBy { it.key() }
    val steps = ArrayList<Map<String, Any?>>()
    res["steps"] = steps
    var product = byId.getValue(order[0])
    for (next in order.drop(1)) {
        val ts = System.nanoTime()
        product = Multiplier(product, byId.getValue(next)).multiply()
        steps += mapOf("with" to next, "states" to product.states.size, "transitions" to product.transitions.size,
            "ms" to (System.nanoTime() - ts) / 1_000_000)
        println("# step ${next}: ${product.states.size} states, ${product.transitions.size} transitions")
        System.out.flush()
    }
    res["product_states"] = product.states.size
    res["product_transitions"] = product.transitions.size
    res["multiply_ms"] = (System.nanoTime() - t0) / 1_000_000
    val fr = findFirstReactions(system, product)
    res["first_reactions"] = fr.size
    val late = findLateGuards(system)
    val neverSent = findNeverSentEvents(original)
    if (neverSent.isNotEmpty()) res["never_sent_events"] = neverSent.map { "${it.first}: ${it.second}" }
    res["applicable"] = when {
        callbacks.isNotEmpty() -> "no (callback)"
        late.isNotEmpty() -> "no (late guard)"
        fr.isNotEmpty() -> "manual"
        else -> "automatic"
    }
    val te = System.nanoTime()
    res["equivalent"] = checkEquivalence(original, product)
    res["equivalence_ms"] = (System.nanoTime() - te) / 1_000_000
    // exact: all reachable pairs of states, all events, all combinations of the conditions the guards ask for
    val tx = System.nanoTime()
    val exact = checkEquivalenceExact(original, listOf(product))
    res["equivalent_all_words"] = exact.equivalent && exact.complete
    res["exact_cases"] = exact.cases
    res["exact_ms"] = (System.nanoTime() - tx) / 1_000_000
    res["reachable_combinations"] = ReachableProduct(original).build(simplify = false).states.size
    res["status"] = "ok"
    return res
}

fun main(args: Array<String>) {
    when (args.getOrNull(0)) {
        "export" -> exportBuiltIn(File(args[1]))
        "run" -> {
            val r = try { run(File(args[1])) } catch (e: Throwable) {
                e.printStackTrace()
                mapOf("system" to File(args[1]).nameWithoutExtension, "status" to "error",
                    "error" to (e.javaClass.simpleName + ": " + (e.message ?: "")).take(300))
            }
            println("RESULT " + Json.write(r).replace("\n", ""))
        }
        else -> println("usage: export <dir> | run <system.json>")
    }
}
