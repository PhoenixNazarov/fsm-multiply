"""results.jsonl -> RESULTS.md (summary table of the benchmark run)."""
import json
import os
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
rows = [json.loads(l) for l in open(os.path.join(HERE, "results.jsonl"), encoding="utf-8") if l.strip()]
systems = {}
for f in os.listdir(os.path.join(HERE, "systems")):
    d = json.load(open(os.path.join(HERE, "systems", f), encoding="utf-8"))
    systems[f[:-5]] = d


def short(name):
    return name.replace("unimod__", "").replace("__", "/")


out = ["# Benchmark results", "",
       "Columns: automata, states and transitions of the original system; nesting links and depth; upper bound of the",
       "number of product states (product of the numbers of states); states and transitions of the product after each",
       "multiplication step; applicability of stage 1 (automatic / manual: first-reaction cases to confirm); equivalence",
       "of the product and the original system on ALL input sequences (every reachable pair of states, every event, every",
       "combination of the conditions the guards ask for); time of the multiplication and of this exact check.", "",
       "| system | aut. | states | trans. | nest. links | depth | upper bound | product states by step | product trans. | stage 1 | equivalent | mult., s | check, s |",
       "|---|---|---|---|---|---|---|---|---|---|---|---|---|"]
def links(r):
    d = systems[r["system"]]
    return sum(len(st.get("nested", [])) for a in d["automata"] for st in a["states"])


for r in sorted(rows, key=lambda r: (links(r) == 0, r["system"])):
    if r.get("status") != "ok":
        d = systems[r["system"]]
        out.append("| %s | %d | %d | %d | %d | | | | | %s | | | |" % (
            short(r["system"]), len(d["automata"]), sum(len(a["states"]) for a in d["automata"]),
            sum(len(a["transitions"]) for a in d["automata"]), links(r), r["status"]))
        continue
    first = next(a for a in systems[r["system"]]["automata"] if a["id"] == r["order"][0])
    steps = " → ".join([str(len(first["states"]))] +
                       [str(s["states"]) for s in r.get("steps", [])])
    out.append("| %s | %d | %d | %d | %d | %d | %d | %s | %d | %s | %s | %.1f | %.1f |" % (
        short(r["system"]), r["automata"], r["states"], r["transitions"], r["nesting_links"], r["nesting_depth"],
        r["upper_bound"], steps, r["product_transitions"], r["applicable"], "yes" if r["equivalent_all_words"] else "**no**",
        r["multiply_ms"] / 1000, r["exact_ms"] / 1000))
nested = [r for r in rows if links(r) > 0]
ok = [r for r in rows if r.get("status") == "ok"]
out += ["", "Systems: %d, with nested automata: %d. Multiplied: %d, equivalent: %d. Stage 1: automatic %d, manual %d." % (
    len(rows), len(nested), len(ok), sum(1 for r in ok if r["equivalent_all_words"]),
    sum(1 for r in ok if r["applicable"] == "automatic"), sum(1 for r in ok if r["applicable"] == "manual"))]
open(os.path.join(HERE, "RESULTS.md"), "w", encoding="utf-8").write("\n".join(out) + "\n")
print("\n".join(out[-1:]))
