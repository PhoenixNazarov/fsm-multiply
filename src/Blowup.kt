import java.io.File

// Shows why the product of a system is large: which automata, states and transitions multiply the combinations.
//   java -cp <jar> BlowupKt system.json [root of a part]
// The product itself is not built; all numbers are exact counts over the reachable combinations of states.

private class Names(val byId: Map<String, Automaton>) {
    private fun state(a: String, s: Int) = "$s «${byId.getValue(a).getState(s).name}»"
    fun transition(a: String, t: Transition) = "$a: ${state(a, t.fromStateId)} → ${state(a, t.toStateId)} по ${t.eventId}" +
        (if (t.inputIds.isEmpty()) "" else " [${t.inputIds.joinToString(" & ")}]")
}

class Blowup(private val system: List<Automaton>, private val members: List<String>) {
    private val byId = system.associateBy { it.id.first() }
    private val n = Names(byId)
    private val ix = members.withIndex().associate { (i, m) -> m to i }
    private val starts = members.map { byId.getValue(it).startStateId }

    /** Which members are active in a combination: those without a parent among the members and what they nest. */
    private val nestedSomewhere = members.flatMap { m -> byId.getValue(m).states.flatMap { it.nestedFsmIds } }.toSet()
    private fun active(c: List<Int>): Set<String> {
        val res = members.filter { it !in nestedSomewhere }.toMutableSet()
        val queue = ArrayDeque(res)
        while (queue.isNotEmpty()) {
            val m = queue.removeFirst()
            byId.getValue(m).getState(c[ix.getValue(m)]).nestedFsmIds.forEach { if (it in ix && res.add(it)) queue += it }
        }
        return res
    }

    private fun pct(a: Int, b: Int) = "%d %%".format(100L * a / b)

    fun report(seconds: Int = 45): String {
        val sb = StringBuilder()
        fun line(t: String = "") { sb.appendLine(t) }
        val walker = ReachableProduct(system, members)
        // first way into every combination, and the first ways an automaton falls asleep outside its start state
        val parent = HashMap<List<Int>, ReachableProduct.Case>()
        class Sleep(var count: Int = 0, val example: ReachableProduct.Case)
        val sleeps = LinkedHashMap<Triple<String, Int, Transition>, Sleep>()
        val arcs = HashSet<List<Any>>()
        val arcsOf = HashMap<Pair<String, Transition>, Int>()
        val asked = HashMap<String, Int>()
        var cases = 0L
        val t0 = System.currentTimeMillis()
        val all = walker.walk { c ->
            cases++
            if (c.to !in parent && c.to != walker.start) parent[c.to] = c
            c.conditions.keys.forEach { asked.merge(it, 1, Int::plus) }
            if (c.to != c.from || c.outputs.isNotEmpty()) {
                if (arcs.add(listOf(c.from, c.event, c.to, c.outputs.map { it.id }))) c.fired.distinct().forEach { arcsOf.merge(it, 1, Int::plus) }
            }
            if (c.to != c.from) {
                val before = active(c.from); val after = active(c.to)
                for (m in before - after) {
                    val q = c.to[ix.getValue(m)]
                    if (q == starts[ix.getValue(m)]) continue
                    // the transition of the nearest ancestor that switched m off
                    val cause = c.fired.lastOrNull { (a, t) -> a != m && t.fromStateId != t.toStateId && m in partOf(system, a) } ?: continue
                    sleeps.getOrPut(Triple(m, q, cause.second)) { Sleep(0, c) }.count++
                }
            }
        }.toList()
        val total = all.size
        val walkMs = System.currentTimeMillis() - t0
        val upper = members.fold(1L) { p, m -> p * byId.getValue(m).states.size }
        line("Автоматы: ${members.joinToString()}"); line("Верхняя оценка: $upper. Достижимых сочетаний: $total. Разных переходов: ${arcs.size} (случаев: $cases).")

        line(); line("1. СПЯЩИЕ АВТОМАТЫ. Вложенный автомат помнит состояние, пока родитель вне состояния вложенности; эта память умножает сочетания.")
        fun forget(who: Set<String>) = all.map { c -> val act = active(c); c.mapIndexed { i, q -> if (members[i] in who && members[i] !in act) starts[i] else q } }.toSet().size
        val memory = members.filter { it in nestedSomewhere }.map { it to forget(setOf(it)) }.sortedBy { it.second }
        for ((m, k) in memory) if (k < total) line("   $m: без его памяти было бы $k (−${pct(total - k, total)})")
        val everybody = forget(members.toSet())
        line(if (everybody == total) "   Лишней памяти нет." else "   Без памяти всех спящих: $everybody (−${pct(total - everybody, total)})")
        val bySleeper = sleeps.entries.groupBy { it.key.first }
        for ((m, list) in bySleeper) {
            line("   $m засыпает не в начальном состоянии из-за переходов:")
            list.groupBy { it.key.third }.entries.sortedByDescending { g -> g.value.sumOf { it.value.count } }.take(8).forEach { (t, g) ->
                val owner = system.first { a -> a.transitions.any { it === t } }.id.first()
                line("      ${n.transition(owner, t)} — $m остаётся в ${g.map { it.key.second }.distinct().sorted().joinToString()}")
            }
            val first = list.minByOrNull { path(parent, it.value.example.from).size }!!
            line("      пример: " + example(path(parent, first.value.example.from) + first.value.example))
        }

        line(); line("2. НЕЗАВИСИМЫЕ ЧАСТИ. Если части почти не влияют друг на друга, их размеры умножаются; отдельно они складываются.")
        for (r in members.filter { it in nestedSomewhere }) {
            val part = partOf(system, r).filter { it in ix }
            val rest = members - part.toSet()
            if (rest.isEmpty()) continue
            val a = all.map { c -> part.map { c[ix.getValue(it)] } }.toSet().size
            val b = all.map { c -> rest.map { c[ix.getValue(it)] } }.toSet().size
            if (a > 1 && b > 1 && total > 2 * (a + b)) line("   ${part.joinToString("+")}: $a, остальные: $b; вместе $total (${pct(total, a * b)} от $a·$b), отдельно ${a + b}")
        }

        line(); line("3. ПЕРЕХОДЫ, которые есть в наибольшем числе переходов произведения.")
        arcsOf.entries.sortedByDescending { it.value }.take(8).forEach { (k, v) -> line("   $v (${pct(v, arcs.size)})  ${n.transition(k.first, k.second)}") }
        line("   Условия, которые чаще всего делят шаг на случаи: " + asked.entries.sortedByDescending { it.value }.take(8).joinToString { "${it.key} (${100 * it.value / cases} %)" })

        line(); line("4. ЧТО, ЕСЛИ УБРАТЬ ПЕРЕХОД (сколько сочетаний исчезнет). Большое число: стоит проверить, нужен ли он и не поставить ли на него блокировку.")
        val candidates = members.flatMap { m -> byId.getValue(m).transitions.filter { it.fromStateId != it.toStateId }.map { m to it } }
            .groupBy { (m, t) -> listOf(m, t.fromStateId, t.toStateId, t.inputIds.toSet()) }.values.toList()
        val each = maxOf(1, walkMs)
        val threads = 3
        if (candidates.size * each / threads > seconds * 1000L) line("   Пропущено: ${candidates.size} переходов по ${each / 1000.0} с. Запустите для части: ${members.filter { it in nestedSomewhere && partOf(system, it).size > 1 }.joinToString()}.")
        else {
            val pool = java.util.concurrent.Executors.newFixedThreadPool(threads)
            val res = candidates.map { g -> pool.submit<Pair<List<Pair<String, Transition>>, Int>> {
                g to ReachableProduct(system, members).apply { disabled = g.map { it.second.uuid }.toSet() }.walk { }.size
            } }.map { it.get() }
            pool.shutdown()
            res.filter { it.second < total }.sortedBy { it.second }.take(12).forEach { (g, k) ->
                val (m, t) = g[0]
                line("   −${total - k} (${pct(total - k, total)})  ${n.transition(m, t.copy(eventId = g.map { it.second.eventId }.distinct().joinToString("/")))}")
            }
        }
        return sb.toString()
    }

    private fun path(parent: Map<List<Int>, ReachableProduct.Case>, to: List<Int>): List<ReachableProduct.Case> {
        val res = ArrayDeque<ReachableProduct.Case>()
        var c = to
        while (true) { val p = parent[c] ?: break; res.addFirst(p); c = p.from }
        return res
    }

    private fun example(p: List<ReachableProduct.Case>) = p.joinToString("; ") { c ->
        val yes = c.conditions.filterValues { it }.keys
        c.event + (if (yes.isEmpty()) "" else " (${yes.joinToString()})") + " ⇒ " +
            members.indices.filter { c.from[it] != c.to[it] }.joinToString(", ") { "${members[it]}: ${c.from[it]}→${c.to[it]}" }.ifEmpty { "—" }
    }
}

fun main(args: Array<String>) {
    val system = systemFromJson(File(args[0]).readText()).automata
    val root = args.getOrNull(1)
    println(Blowup(system, if (root == null) system.map { it.id.first() } else partOf(system, root)).report())
}
