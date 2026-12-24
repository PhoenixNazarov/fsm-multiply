// A system of automata as JSON: the format of the benchmark in benchmark/systems.
//
// {"name": ..., "source": {...}, "automata": [
//   {"id": "A1", "name": ..., "start": 0,
//    "states": [{"id": 0, "name": ..., "nested": ["A2"]}],
//    "events": [{"id": "e1", "kind": "env"},                       // environment event, condition x / !x, output z
//               {"id": "e2", "kind": "from", "automaton": "A1"},   // AutomationEventInput
//               {"id": "y2=3", "kind": "state", "automaton": "A2", "state": 3, "eq": true}],
//    "transitions": [{"from": 0, "to": 1, "event": "e1", "guard": ["x1", "!x2"], "outputs": ["z1"]}]}]}

object Json {
    fun parse(text: String): Any? = Parser(text).run { val v = value(); ws(); require(i == s.length) { "trailing data" }; v }

    private class Parser(val s: String) {
        var i = 0
        fun ws() { while (i < s.length && s[i].isWhitespace()) i++ }
        fun value(): Any? {
            ws()
            return when (val c = s[i]) {
                '{' -> obj()
                '[' -> arr()
                '"' -> str()
                't' -> { i += 4; true }
                'f' -> { i += 5; false }
                'n' -> { i += 4; null }
                else -> if (c == '-' || c.isDigit()) num() else error("bad json at $i")
            }
        }
        fun obj(): Map<String, Any?> {
            val m = LinkedHashMap<String, Any?>(); i++; ws()
            if (s[i] == '}') { i++; return m }
            while (true) {
                ws(); val k = str(); ws(); require(s[i] == ':'); i++
                m[k] = value(); ws()
                if (s[i] == ',') { i++; continue }
                require(s[i] == '}'); i++; return m
            }
        }
        fun arr(): List<Any?> {
            val l = ArrayList<Any?>(); i++; ws()
            if (s[i] == ']') { i++; return l }
            while (true) {
                l += value(); ws()
                if (s[i] == ',') { i++; continue }
                require(s[i] == ']'); i++; return l
            }
        }
        fun str(): String {
            require(s[i] == '"'); i++
            val b = StringBuilder()
            while (s[i] != '"') {
                if (s[i] == '\\') {
                    i++
                    when (val c = s[i]) {
                        'n' -> b.append('\n'); 't' -> b.append('\t'); 'r' -> b.append('\r')
                        'b' -> b.append('\b'); 'f' -> b.append('\u000c')
                        'u' -> { b.append(s.substring(i + 1, i + 5).toInt(16).toChar()); i += 4 }
                        else -> b.append(c)
                    }
                } else b.append(s[i])
                i++
            }
            i++
            return b.toString()
        }
        fun num(): Number {
            val st = i
            while (i < s.length && (s[i].isDigit() || s[i] in "-+.eE")) i++
            val t = s.substring(st, i)
            return if (t.any { it in ".eE" }) t.toDouble() else t.toLong()
        }
    }

    fun write(v: Any?, indent: String = ""): String = when (v) {
        null -> "null"
        is String -> "\"" + v.replace("\\", "\\\\").replace("\"", "\\\"").replace("\n", "\\n") + "\""
        is Number, is Boolean -> v.toString()
        is Map<*, *> -> if (v.isEmpty()) "{}" else v.entries.joinToString(",\n", "{\n", "\n$indent}") { (k, x) ->
            "$indent \"$k\": " + write(x, "$indent ")
        }
        is List<*> -> if (v.isEmpty()) "[]" else if (v.all { it !is Map<*, *> && it !is List<*> })
            v.joinToString(", ", "[", "]") { write(it) }
        else v.joinToString(",\n", "[\n", "\n$indent]") { "$indent " + write(it, "$indent ") }
        else -> error("cannot write $v")
    }
}

data class SystemSpec(val name: String, val source: Map<String, Any?>, val automata: List<Automaton>)

@Suppress("UNCHECKED_CAST")
fun systemFromJson(text: String): SystemSpec {
    val root = Json.parse(text) as Map<String, Any?>
    val automata = (root["automata"] as List<Map<String, Any?>>).map { a ->
        val id = a["id"] as String
        val b = AutomatonBuilder(a["name"] as String, listOf(id), (a["start"] as Number).toInt())
        for (e in a["events"] as List<Map<String, Any?>>) {
            val eid = e["id"] as String
            when (e["kind"]) {
                "env" -> b.environmentEvent(eid, e["description"] as String?)
                "from" -> b.automationEvent(eid, e["automaton"] as String, e["description"] as String?)
                "state" -> b.automationStateEvent(
                    eid, e["automaton"] as String, e["description"] as String?,
                    (e["state"] as Number).toInt(), e["eq"] as Boolean? ?: true
                )
                else -> error("unknown event kind ${e["kind"]}")
            }
        }
        for (s in a["states"] as List<Map<String, Any?>>) {
            b.state(
                (s["id"] as Number).toInt(), s["name"] as String,
                (s["enter"] as List<String>?) ?: listOf(), (s["nested"] as List<String>?) ?: listOf()
            )
        }
        for (t in a["transitions"] as List<Map<String, Any?>>) {
            b.transition(
                (t["from"] as Number).toInt(), (t["to"] as Number).toInt(), t["event"] as String,
                (t["guard"] as List<String>?) ?: listOf(), (t["outputs"] as List<String>?) ?: listOf()
            )
        }
        b.build()
    }
    return SystemSpec(root["name"] as String, (root["source"] as Map<String, Any?>?) ?: mapOf(), automata)
}

fun systemToJson(name: String, source: Map<String, Any?>, automata: List<Automaton>): String = Json.write(
    mapOf(
        "name" to name, "source" to source,
        "automata" to automata.map { a ->
            mapOf(
                "id" to a.id.first(), "name" to a.name, "start" to a.startStateId,
                "states" to a.states.map { s ->
                    mapOf("id" to s.id, "name" to s.name, "enter" to s.enterEventsId, "nested" to s.nestedFsmIds)
                },
                "events" to a.events.map { e ->
                    when (e) {
                        is EnvironmentEventInput -> mapOf("id" to e.id, "kind" to "env", "description" to e.description)
                        is AutomationEventInput ->
                            mapOf("id" to e.id, "kind" to "from", "automaton" to e.automationId, "description" to e.description)
                        is AutomationStateEventInput -> mapOf(
                            "id" to e.id, "kind" to "state", "automaton" to e.automationId,
                            "state" to e.stateId, "eq" to e.eq, "description" to e.description
                        )
                    }
                },
                "transitions" to a.transitions.map { t ->
                    mapOf(
                        "from" to t.fromStateId, "to" to t.toStateId, "event" to t.eventId,
                        "guard" to t.inputIds, "outputs" to t.enterEventsId
                    )
                },
            )
        },
    )
) + "\n"
