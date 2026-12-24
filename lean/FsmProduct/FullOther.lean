/-
The general theorem applied to the other systems of `Concrete/Data`, among them the diesel generator (nine
automata, transitions on "any other event"). For each system one check of the hypotheses is made by the kernel.
-/
import FsmProduct.FullLink
import Concrete.Data.DieselGenerator
import Concrete.Data.Pcdk
import Concrete.Data.VendingVendingMachine
import Concrete.Data.PlatesCore
import Concrete.Data.PlatesFlyingPlate
import Concrete.Data.LaRedadaGameModel

namespace Fsm.FullGame

/-- The product in the order `a, b, rest` gives the outputs of the simulator on all words. -/
def ProductOk (S : Concrete.System) (a b : Nat) (rest : List Nat) : Prop :=
  ∀ (fuel depth : Nat), fuel ≤ depth → S.length + 4 ≤ depth → ∀ (w : List Concrete.Letter) (outs : List (List Nat)),
    Concrete.outputs S fuel w = some outs →
    let P := (ofConcrete S).productF depth a b rest
    (P.run (entryOf S) (ofConcrete S).startConfig (w.map toInput) P.start).map (·.2) = outs

theorem productOk (S : Concrete.System) (a b : Nat) (rest : List Nat)
    (h : fullCheck (ofConcrete S) (entryOf S) (eventsOf S) a b rest = true) : ProductOk S a b rest :=
  fun fuel depth hf hd w outs ho => product_outputs S a b rest h fuel depth hf hd w outs ho

/-- The diesel generator, order A20, A0, A1, A15, A3, A8, A7, A72, A71 (the order chosen by the program). -/
theorem diesel_ok : ProductOk Concrete.DieselGenerator.sys 3 0 [1, 2, 4, 8, 5, 7, 6] := productOk _ _ _ _ (by decide +kernel)
theorem pcdk_ok : ProductOk Concrete.Pcdk.sys 0 2 [3, 1] := productOk _ _ _ _ (by decide +kernel)
theorem vending_ok : ProductOk Concrete.VendingVendingMachine.sys 0 1 [] := productOk _ _ _ _ (by decide +kernel)
theorem platesCore_ok : ProductOk Concrete.PlatesCore.sys 0 1 [] := productOk _ _ _ _ (by decide +kernel)
theorem flyingPlate_ok : ProductOk Concrete.PlatesFlyingPlate.sys 0 2 [1, 3, 4] :=
  productOk _ _ _ _ (by decide +kernel)
theorem laRedada_ok : ProductOk Concrete.LaRedadaGameModel.sys 0 1 [2] := productOk _ _ _ _ (by decide +kernel)

end Fsm.FullGame
