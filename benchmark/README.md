# Benchmark of real systems of nested automata

`systems/` holds systems of interacting automata in the JSON format read by `src/SystemJson.kt`.
`run_all.sh` multiplies each of them (stage 1, then the multiplication step by step) and checks the product
against the original system; results go to `results.jsonl`, the summary table to `RESULTS.md`.

## Sources

* `game*.json`, `diesel_generator.json` – the systems of this repository (`tests/`): the slot machine of the
  previous work, the same before corrections, the slot machine with jackpot (all nesting cases) and the first
  transfer of a fragment of the diesel generator control system. This transfer is INCOMPLETE (ten events never
  arrive, nested automata are not initialised on entry); the model checked against the source is in `diesel/`.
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

## Exact check

Equivalence is checked on all input sequences, not up to a length (`checkEquivalenceExact` in `src/Modulator.kt`):
all reachable pairs (states of the system, state of the product) are visited, every event is given with every
combination of the conditions the guards ask for. All 37 systems pass. `src/ReachableProduct.kt` builds the product
at once, by the rules of the system; for all 37 systems it has as many states as the pairwise product.

## The diesel generator

Source: Tukkel, Shalyto, 2002, https://is.ifmo.ru/download/short_dg.pdf. The files in `diesel/`:

| file | what | reachable combinations |
|---|---|---|
| `diesel_source.json` | the fragment as in the source (20 differences of the first transfer corrected) | 12 558 |
| `diesel_reset.json` | A8, A1, A15 are quietly reset when their parent leaves the state: the source initialises them on every entry anyway | 1 760 |
| `diesel_reduced.json` | compound conditions are single inputs, as the functions C721, C722 of the source | 1 760 |
| `diesel_corrected.json` | the button "stop" is not accepted at the moment an alarm starts; CHANGES the behaviour, see below | 619 |

The upper bound (product of the numbers of states) is 388 800. The first three files are equivalent to each other
on all input sequences. `z870` ("initialisation of all control automata") has no text in the source; here it means
"all nested automata to state 0". The pairwise multiplier loses addressed events when a transition sends many of
them, so these files are built with `ReachableProduct`, by parts (`multiplyByParts(system, listOf("A7", "A0"))`):

| part | `diesel_reduced`: states / transitions | `diesel_corrected`: states / transitions |
|---|---|---|
| A20 | 3 / 7 | 3 / 7 |
| A7 with A71, A72 | 80 / 3944 | 80 / 3944 |
| A0 with A1, A15, A3, A8 | 41 / 489 | 16 / 169 |

The parts are equivalent to the whole system on all input sequences for both files (`tests/NestedSemanticsTest.kt`).

**Comparison with the source.** The C text of the thirteen functions of the fragment was extracted from the
document, compiled and run side by side with `diesel_source.json` from all 12 558 reachable states with every event
and every combination of the asked conditions (59 million cases): the new states and the outputs are the same. A
deliberately spoiled C text was detected. Assumptions: `e0` comes from outside only before the first start;
automata outside the fragment are free inputs, the states of A74, A77, A78 are never the asked ones. The C text is
not stored here, so this comparison is not part of the tests.

**The defect behind the correction.** If an alarm starts in the same step in which "stop" is pressed (`e30`), A3
begins the normal stop (0 → 2) and A0 goes to an alarm state (6 or 8), where A3 is not nested. A3 sleeps in the
middle of the stop, and after the alarm the next "prepare for start" is answered by a stop. `3_block.py` adds the
guards `!y4`, `y7!=2`, `y7!=4` to the transition 0 → 2 of A3, as `y2=0` was added in the slot machine. The new guards
stop the transition only in steps in which A0 goes to 6 or 8 (tested).

## Why a product is large

    java -Dstdout.encoding=UTF-8 -cp <jar> BlowupKt system.json [root of a part]

`src/Blowup.kt` counts the reachable combinations without building the product and reports: nested automata that
sleep outside their start state, how many combinations this memory costs and which transitions cause it, with an
example; parts that work independently and are better checked separately; transitions and conditions met in most
steps; how many combinations disappear without a given transition. On the slot machine before corrections it names
the two transitions of A0 by `e05` that were corrected by hand, on the diesel generator the transitions of A0 to the
alarm states.

## What the product tells about the system

    java -Dstdout.encoding=UTF-8 -cp <jar> FindingsKt system.json [root of a part]

`src/Findings.kt` looks for places worth the developer's attention; `findings.sh` runs it on all systems, the table
is in `FINDINGS.md`. Let P be the number of reachable combinations of states, K the same number when every sleeping
automaton (a nested automaton whose parent is outside the state of nesting) is put to its start state, M the number
of states of the minimal automaton, and H the sum-instead-of-product bound: for a parent, the sum over its states of
the products of the sizes of the automata nested in the state.

* **Size.** K <= H always. If no two reachable combinations differ only in sleeping automata, then P = K <= H. So
  P > H is possible only when some nested automaton remembers its state while it sleeps.
* **Two kinds of memory.** Two combinations that differ only in sleeping automata either answer alike to every
  input sequence, or some sequence shows the difference. In the first case the memory is harmless: the minimal
  automaton forgets it, and if all memory is harmless then M <= K <= H. In the second case the program prints a
  shortest sequence; the developer decides whether the difference is intended.
* **Transitions that never fire** and states that are never entered can be removed without a change of behaviour.
  All conditions are taken as independent inputs, so "never" is exact.

Both known defects are found this way without a hint: A2 of the slot machine before the corrections (P/K = 2.4, two
combinations without exit) and A3 of the diesel generator (P/K = 1.9); in the corrected systems P = K = M. The first
transfer of the diesel generator is exposed at once: 79 of 109 transitions never fire. In `game_jackpot` the memory
of A3 is intended (A0 addresses an event to the sleeping A3). The memory found in the UniMod models has not been
reviewed: the models are executed under the semantics of this repository, see above.

## What the first transfer of the diesel generator showed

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
