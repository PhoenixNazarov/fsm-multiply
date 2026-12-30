"""Table of benchmark/FINDINGS.md from findings.jsonl. python findings_table.py findings.jsonl"""
import json, sys
rows = [json.loads(l) for l in open(sys.argv[1])]
print("""# What the product tells about the systems

Made by `benchmark/findings.sh` (`src/Findings.kt`). Columns:

* **upper** – the product of the numbers of states; **H** – the largest size a system can have if no nested automaton
  remembers its state while it sleeps (the sum over the states of a parent of the products over the automata nested
  in the state);
* **P** – reachable combinations of states (states of the product); **K** – the same when every sleeping automaton
  is put to its start state; **M** – states of the minimal automaton;
* **memory** – nested automata that sleep in different states: *harmless* if this never changes the behaviour,
  *seen* if some input sequence shows the difference (the program prints a shortest one);
* **never fire** – transitions of the original automata that fire in no reachable case; **never entered** – states;
* **no exit** – combinations that cannot be left (final states of UniMod models are among them).

Always K <= H, K <= P, M <= P. Without memory P = K. If no memory is seen, M <= K.
`diesel_source` (12 558 combinations, 59 million cases) is not in the table: it takes too long as a whole;
`diesel_reduced` is equivalent to it.

| system | aut. | upper | H | P | K | M | P/K | harmless memory | seen memory | never fire | never entered | no exit |
|---|---|---|---|---|---|---|---|---|---|---|---|---|""")
for r in rows:
    c = r['complete']
    print(f"| {r['system']} | {r['automata']} | {r['upper']} | {r['hier']} | {r['P']} | {r['K']} | {r['M'] if c else '–'} | {r['P']/r['K']:.1f} | "
          f"{', '.join(r['harmless']) if c else '–'} | {', '.join(r['observable']) if c else '–'} | {r['dead_transitions']} of {r['transitions']} | {r['dead_states']} | {r['traps'] if c else '–'} |")
nested = [r for r in rows if r['automata'] > 1 and r['complete']]
none = [r for r in nested if not r['harmless'] and not r['observable']]
seen = [r for r in nested if r['observable']]
print(f"\nSystems of several automata with all numbers: {len(nested)}. No memory of sleeping automata: {len(none)}. "
      f"Only harmless memory: {len(nested) - len(none) - len(seen)}. Memory that is seen: {len(seen)}.")
