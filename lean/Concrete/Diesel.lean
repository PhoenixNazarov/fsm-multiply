import Concrete.DieselPart1
import Concrete.DieselPart2
/-!
# The diesel generator: 9 automata, the product has 129 states and 3642 transitions

The statement is the same as in `Theorems.lean`, with one restriction on the events.  The letters are the six
events that trigger transitions of the system (`DieselGenerator.events`) and any events unknown to the system.
Excluded are the ids of outputs and conditions sent "as an event" (the Kotlin function `checkEquivalence`
excludes them too): the simulator would hand such an event to the first automaton that declares this id, even a
nested one that is not active, and its `"*"` transition would fire (`diesel_restriction_needed` below).
The values of the conditions are arbitrary.
-/

namespace Concrete

theorem diesel_checked :
    check DieselGenerator.sys DieselGenerator.prod 64 DieselGenerator.events DieselGenerator.pairs = true :=
  check_of_blocks (by decide +kernel) (by decide +kernel) (by decide) (diesel_blocks1.append diesel_blocks2)

theorem diesel_data_ok : wellFormed DieselGenerator.sys = true ∧ wellFormed DieselGenerator.prod = true ∧
    isSingle DieselGenerator.prod = true := by
  decide +kernel

theorem diesel_equivalent (w : List Letter)
    (hw : ∀ l ∈ w, Allowed DieselGenerator.sys DieselGenerator.prod DieselGenerator.events l.1) :
    ∃ outs, ∀ fuel, 64 ≤ fuel →
      outputs DieselGenerator.sys fuel w = some outs ∧ outputs DieselGenerator.prod fuel w = some outs :=
  sound_on diesel_checked w hw

/-- The id of the condition x220 (20) sent as an event: the nested automaton A0 reacts to it on its own, without
its parent A20, and outputs z290_1 (40).  The product has no such reaction. -/
theorem diesel_restriction_needed : ∃ w : List Letter,
    outputs DieselGenerator.sys 64 w = some [[40]] ∧ outputs DieselGenerator.prod 64 w = some [[]] :=
  ⟨[(20, fun _ => true)], by decide +kernel, by decide +kernel⟩

end Concrete

#print axioms Concrete.diesel_equivalent
