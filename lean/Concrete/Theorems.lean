import Concrete.Check
import Concrete.Data.Pcdk
import Concrete.Data.Game
import Concrete.Data.GameJackpot
import Concrete.Data.VendingVendingMachine
import Concrete.Data.PlatesCore
import Concrete.Data.PlatesFlyingPlate
import Concrete.Data.LaRedadaGameModel
import Concrete.Data.PcdkWrong
/-!
# The product gives the same outputs as the system on ALL finite words

A word is a list of letters; a letter is an event (any number, also an unknown one) and the values of all
environment conditions at this step.  `outputs S fuel w` is the list of outputs for every step of `w`, starting
from the start states; it is `none` only if the fuel has run out, and the theorems say that this does not
happen for any fuel from 64.  All checks are made by the Lean kernel (`decide +kernel`).
-/

namespace Concrete

/-! Four automata: P with nested C and D, D with nested K (events `e`, conditions x1, x2, x3).  The product: 8 states, 64 transitions. -/

theorem pcdk_checked : checkAll Pcdk.sys Pcdk.prod 64 Pcdk.events Pcdk.pairs = true := by
  decide +kernel

theorem pcdk_data_ok : wellFormed Pcdk.sys = true ∧ wellFormed Pcdk.prod = true ∧ isSingle Pcdk.prod = true := by
  decide +kernel

theorem pcdk_equivalent (w : List Letter) :
    ∃ outs, ∀ fuel, 64 ≤ fuel →
      outputs Pcdk.sys fuel w = some outs ∧ outputs Pcdk.prod fuel w = some outs :=
  sound pcdk_checked w

/-! The slot machine of the previous work: A0, A1, A2.  The product: 9 states, 19 transitions. -/

theorem game_checked : checkAll Game.sys Game.prod 64 Game.events Game.pairs = true := by
  decide +kernel

theorem game_data_ok : wellFormed Game.sys = true ∧ wellFormed Game.prod = true ∧ isSingle Game.prod = true := by
  decide +kernel

theorem game_equivalent (w : List Letter) :
    ∃ outs, ∀ fuel, 64 ≤ fuel →
      outputs Game.sys fuel w = some outs ∧ outputs Game.prod fuel w = some outs :=
  sound game_checked w

/-! The slot machine with the jackpot from the paper: A0 ... A4.  The product: 9 states, 25 transitions. -/

theorem game_jackpot_checked : checkAll GameJackpot.sys GameJackpot.prod 64 GameJackpot.events GameJackpot.pairs = true := by
  decide +kernel

theorem game_jackpot_data_ok : wellFormed GameJackpot.sys = true ∧ wellFormed GameJackpot.prod = true ∧ isSingle GameJackpot.prod = true := by
  decide +kernel

theorem game_jackpot_equivalent (w : List Letter) :
    ∃ outs, ∀ fuel, 64 ≤ fuel →
      outputs GameJackpot.sys fuel w = some outs ∧ outputs GameJackpot.prod fuel w = some outs :=
  sound game_jackpot_checked w

/-! UniMod example `vending`: 2 automata.  The product: 8 states, 33 transitions. -/

theorem vending_checked : checkAll VendingVendingMachine.sys VendingVendingMachine.prod 64 VendingVendingMachine.events VendingVendingMachine.pairs = true := by
  decide +kernel

theorem vending_data_ok : wellFormed VendingVendingMachine.sys = true ∧ wellFormed VendingVendingMachine.prod = true ∧ isSingle VendingVendingMachine.prod = true := by
  decide +kernel

theorem vending_equivalent (w : List Letter) :
    ∃ outs, ∀ fuel, 64 ≤ fuel →
      outputs VendingVendingMachine.sys fuel w = some outs ∧ outputs VendingVendingMachine.prod fuel w = some outs :=
  sound vending_checked w

/-! UniMod example `plates` (Core): 2 automata.  The product: 13 states, 35 transitions. -/

theorem plates_core_checked : checkAll PlatesCore.sys PlatesCore.prod 64 PlatesCore.events PlatesCore.pairs = true := by
  decide +kernel

theorem plates_core_data_ok : wellFormed PlatesCore.sys = true ∧ wellFormed PlatesCore.prod = true ∧ isSingle PlatesCore.prod = true := by
  decide +kernel

theorem plates_core_equivalent (w : List Letter) :
    ∃ outs, ∀ fuel, 64 ≤ fuel →
      outputs PlatesCore.sys fuel w = some outs ∧ outputs PlatesCore.prod fuel w = some outs :=
  sound plates_core_checked w

/-! UniMod example `plates` (FlyingPlate): 5 automata, nesting depth 2.  The product: 31 states, 145 transitions. -/

theorem flying_plate_checked : checkAll PlatesFlyingPlate.sys PlatesFlyingPlate.prod 64 PlatesFlyingPlate.events PlatesFlyingPlate.pairs = true := by
  decide +kernel

theorem flying_plate_data_ok : wellFormed PlatesFlyingPlate.sys = true ∧ wellFormed PlatesFlyingPlate.prod = true ∧ isSingle PlatesFlyingPlate.prod = true := by
  decide +kernel

theorem flying_plate_equivalent (w : List Letter) :
    ∃ outs, ∀ fuel, 64 ≤ fuel →
      outputs PlatesFlyingPlate.sys fuel w = some outs ∧ outputs PlatesFlyingPlate.prod fuel w = some outs :=
  sound flying_plate_checked w

/-! UniMod example `la_redada` (GameModel): 3 automata, nesting depth 2.  The product: 40 states, 128 transitions. -/

theorem la_redada_game_checked : checkAll LaRedadaGameModel.sys LaRedadaGameModel.prod 64 LaRedadaGameModel.events LaRedadaGameModel.pairs = true := by
  decide +kernel

theorem la_redada_game_data_ok : wellFormed LaRedadaGameModel.sys = true ∧ wellFormed LaRedadaGameModel.prod = true ∧ isSingle LaRedadaGameModel.prod = true := by
  decide +kernel

theorem la_redada_game_equivalent (w : List Letter) :
    ∃ outs, ∀ fuel, 64 ≤ fuel →
      outputs LaRedadaGameModel.sys fuel w = some outs ∧ outputs LaRedadaGameModel.prod fuel w = some outs :=
  sound la_redada_game_checked w

/-! ## The wrong order of multiplication

The same system P[C, D], D[K], but the automata are multiplied in the order P, D, C, K instead of P, D, K, C.
On one letter - the event `e` with x1, x2, x3 true - the outputs are different. -/

/-- The event `e` (2); the conditions x1, x2, x3 (4, 6, 8) are true. -/
def wrongWord : List Letter := [(2, fun _ => true)]

/-- The system: zC (6), zK (14), zD (10), zP (4).  The product: zK, zC, zD, zP. -/
theorem pcdk_wrong_order : ∀ fuel, 64 ≤ fuel →
    outputs PcdkWrong.sys fuel wrongWord = some [[6, 14, 10, 4]] ∧
    outputs PcdkWrong.prod fuel wrongWord = some [[14, 6, 10, 4]] :=
  fun _ h => ⟨outputs_fuel (n := 64) (by decide +kernel) h, outputs_fuel (n := 64) (by decide +kernel) h⟩

/-- So this product is not equivalent to the system. -/
theorem pcdk_wrong_not_equivalent :
    ¬ ∀ w : List Letter, ∃ outs, ∀ fuel, 64 ≤ fuel →
      outputs PcdkWrong.sys fuel w = some outs ∧ outputs PcdkWrong.prod fuel w = some outs := by
  intro h
  obtain ⟨outs, h⟩ := h wrongWord
  have h1 := h 64 (Nat.le_refl _)
  have h2 := pcdk_wrong_order 64 (Nat.le_refl _)
  rw [h2.1, h2.2] at h1
  have := h1.1.trans h1.2.symm
  simp at this

end Concrete

#print axioms Concrete.pcdk_equivalent
#print axioms Concrete.game_equivalent
#print axioms Concrete.game_jackpot_equivalent
#print axioms Concrete.vending_equivalent
#print axioms Concrete.plates_core_equivalent
#print axioms Concrete.flying_plate_equivalent
#print axioms Concrete.la_redada_game_equivalent
#print axioms Concrete.pcdk_wrong_not_equivalent
