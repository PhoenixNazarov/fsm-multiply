import Concrete.Theorems
/-!
# The checker rejects wrong products

Every transition of the product is broken in two ways: its outputs are changed (the first one is removed, or a
declared id is added if there were none), or its target is changed.
The checker must return `false`.  (The run is a test, the theorem at the end is a kernel-checked example.)
-/

namespace Concrete

inductive Mutation where
  | output | target

/-- Breaks the transition number `k` (over all states). -/
def mutate (m : Mutation) (k : Nat) (P : System) : System :=
  P.map fun A =>
    let n := A.states.length
    let (_, states) := A.states.foldl (fun (i, acc) s =>
      let ts := s.trans.zipIdx.map fun (t, j) => match Nat.beq (i + j) k, m with
        | false, _ => t
        | true, .output => { t with out := match t.out with | [] => (A.events.map (·.1)).take 1 | _ :: r => r }
        | true, .target => { t with to := (t.to + 1) % n }
      (i + s.trans.length, acc ++ [{ s with trans := ts }])) (0, [])
    { A with states := states }

def transCount (P : System) : Nat := (P.map fun A => (A.states.map (·.trans.length)).sum).sum

def report (name : String) (S P : System) (es : List Nat) (R : List Pair) : IO Unit := do
  let ks := List.range (transCount P)
  let rejected (m : Mutation) := (ks.filter fun k => !(checkAll S (mutate m k P) 64 es R)).length
  IO.println s!"{name}: {ks.length} transitions; rejected: {rejected .output} changed outputs, {rejected .target} changed targets"

#eval report "Pcdk" Pcdk.sys Pcdk.prod Pcdk.events Pcdk.pairs
#eval report "Game" Game.sys Game.prod Game.events Game.pairs
#eval report "GameJackpot" GameJackpot.sys GameJackpot.prod GameJackpot.events GameJackpot.pairs

/-- An example checked by the kernel: the jackpot game with the first transition of the product broken. -/
theorem jackpot_mutant_rejected :
    checkAll GameJackpot.sys (mutate .output 0 GameJackpot.prod) 64 GameJackpot.events GameJackpot.pairs = false ∧
    checkAll GameJackpot.sys (mutate .target 0 GameJackpot.prod) 64 GameJackpot.events GameJackpot.pairs = false := by
  decide +kernel

end Concrete
