# Benchmark of real systems of nested automata

`systems/` holds systems of interacting automata in the JSON format read by `src/SystemJson.kt`.
`run_all.sh` multiplies each of them (stage 1, then the multiplication step by step) and checks the product
against the original system; results go to `results.jsonl`, the summary table to `RESULTS.md`.

## Sources

* `game*.json`, `diesel_generator.json` – the systems of this repository (`tests/`): the slot machine of the
  previous work, the same before corrections, the slot machine with jackpot (all nesting cases) and a fragment of
  the diesel generator control system.
* `unimod__*.json` – UniMod projects of the course "Automata-based programming" (ITMO University),
  https://is.ifmo.ru/unimod-projects/. Each file names its project page in `source.url` and the model file in
  `source.file`. The models (`*.unimod`) are taken from the project archives as they are and converted by
  `tools/unimod2json.py`.

Not included: `model-traversing/crossroads` (three independent root machines receive the same events, which the
reference semantics of this repository does not model) and three `lamport` models (flowcharts of an algorithm
without events). `plates/FlyingPlate` is incomplete: its nested machines AG1, AG2, AC are missing in the archive and
were dropped (marked in `source.note`).

## How a UniMod model is converted

* every state machine is an automaton; the machines listed in a state's `subMachineHandles` are nested in it;
* composite states inside one machine are flattened: a transition into a composite state goes to its initial
  substate, transitions of a composite state are inherited by its substates with lower priority;
* guards are put in disjunctive normal form; transitions of one state and one event get mutually exclusive guards
  in their priority order (own transitions before inherited ones, then file order); every DNF term becomes a
  separate transition; a comparison `a <= b` is the negation of `a > b`, `a != b` of `a == b`;
* `*` (any event) is replaced by the events for which the state has no own transition;
* actions on entering a state are appended to every transition into that state (the reference simulator outputs
  them in the same order);
* the root machine declares every event of the system as an environment event, a nested machine declares the
  events it uses as received from its parent.

The converted systems are run under the semantics of this repository (`src/Modulator.kt`): an event goes to the
root automaton, nested automata of the current state react first. The benchmark therefore checks the method on the
structure of real systems; it does not claim that UniMod itself executes them in the same way.

## Before multiplication

`prepareForProduct` (`src/AnyEvent.kt`) brings a system to the form the multiplier takes; the behaviour of the
system does not change, and the product is checked against the original system:

* `*` (any event) is replaced, state by state, by copies of the `*` transitions for every event the automaton can
  receive (external events of the root, events of its parent, events addressed to it) and the state does not
  handle itself;
* actions on entering a state of a nested automaton are moved to the end of every transition into that state.

The equivalence check sends only the events that trigger some transition (outputs are declared as environment
events too, but they are not inputs).

## What the diesel generator showed

It did not finish in 1.5 h. The causes and fixes, each covered by `tests/NestedSemanticsTest.kt`:

* guards were kept as conjunctions and never simplified, so transitions multiplied at every step
  (`src/GuardSimplifier.kt`);
* a data-class hash of the whole automaton was computed on every lookup of a product state, and every state was
  expanded once per incoming transition (`Automaton.hashCode`, `Multiplier.multiply`);
* requirement 3 of the order covered the siblings only: the automata nested in the sibling listed later must be
  multiplied before the sibling listed earlier as well;
* `*` transitions and entry actions of nested automata were handled only partly (see above);
* the case "a nested automaton does not react" ignored conditions on automata not yet multiplied and was limited
  to 10 conditions, so the reaction of the parent was lost in that case.
