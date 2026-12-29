/-
Small systems. They show that
* the hypotheses of the theorems hold for real systems (depth 4, several automata in one
  state, an automaton nested in two different automata, guards on states of other automata);
* requirement 3 cannot be weakened to the old form: `bad_order_differs`;
* requirement 3 must look at automata nested deeper even if the two neighbours themselves have
  no common event: `gap_order_differs`. The current Kotlin check of requirement 3 (in
  `orderConstraints`, value `common`) misses this case;
* the definitions compute (`decide` runs them).
-/
import FsmProduct.Count
import FsmProduct.Check

namespace Fsm.Examples

/-- Events of the examples. -/
inductive E | e1 | e2
  deriving DecidableEq

/-- Values of three conditions x1, x2, x3. -/
abbrev X := Bool × Bool × Bool

/-- An automaton with one state: on `ev` it gives the output `z`. -/
def one (nested : List Nat) (ev : E) (z : String) : Automaton E X String where
  start  := 0
  states := [nested]
  trans  := fun _ e => if e = ev then [⟨fun _ _ => true, 0, [z]⟩] else []

/-- An automaton with two states and the same nested automata in both: on `ev`, if the
guard `g` holds, it goes to the other state and gives the output `z`. -/
def two (nested : List Nat) (ev : E) (g : X → Config → Bool) (z : String) : Automaton E X String where
  start  := 0
  states := [nested, nested]
  trans  := fun s e => if e = ev then [⟨g, 1 - s, [z]⟩] else []

def x1 : X → Config → Bool := fun x _ => x.1
def x2 : X → Config → Bool := fun x _ => x.2.1
def x3 : X → Config → Bool := fun x _ => x.2.2

/-- Outputs of the system and of the product, step by step. -/
def sysOut (S : Sys E X String) (w : List (Input E X)) : List (List String) :=
  (S.run S.ids.length w S.startConfig).map (·.2)
def prodOut (S : Sys E X String) (rest : List Nat) (w : List (Input E X)) : List (List String) :=
  ((S.product S.root rest).run S.startConfig w (S.product S.root rest).start).map (·.2)

/-- One step with event `e1`, all conditions true. -/
def allTrue : List (Input E X) := [⟨.e1, true, true, true⟩]

/-! ### P[C, D], D[K]: the case found on the diesel generator -/

/-- P = 0, C = 1, D = 2, K = 3. -/
def pcdk : Sys E X String where
  ids  := [0, 1, 2, 3]
  root := 0
  aut  := fun
    | 0 => one [1, 2] .e1 "zP"
    | 1 => two [] .e1 x1 "zC"
    | 2 => two [3] .e1 x2 "zD"
    | _ => two [] .e1 x3 "zK"

/-- The system runs C, K, D, P. The product in the order P, D, C, K runs K, C, D, P. -/
theorem bad_order_differs :
    sysOut pcdk allTrue = [["zC", "zK", "zD", "zP"]] ∧
    prodOut pcdk [2, 1, 3] allTrue = [["zK", "zC", "zD", "zP"]] := by decide

/-- The order P, D, C, K satisfies requirement 1 and the old requirement 3 (of two
neighbours, the one listed earlier is multiplied later) ... -/
theorem bad_order_old_requirements :
    IsOrder pcdk [0, 2, 1, 3] ∧ Req1 pcdk [0, 2, 1, 3] ∧ Before [0, 2, 1, 3] 2 1 :=
  ⟨isOrder_of_check (by decide), req1_of_check (by decide), by unfold Before; decide⟩

/-- ... but not the new requirement 3: K, nested in D, must be multiplied before C. -/
theorem bad_order_violates : ¬ Req3 pcdk [0, 2, 1, 3] := by
  intro h
  have := h 0 (by decide) 0 1 2 ⟨[], [2], rfl, by decide⟩ (by decide) (by decide) 3
    (Under.deeper (s := 0) (c := 3) (by decide) (by decide) (by decide) (Under.self (by decide)))
  exact absurd this (by unfold Before; decide)

/-- The order P, D, K, C satisfies all requirements, so the product is right on every word. -/
theorem good_order (w : List (Input E X)) :
    let P := pcdk.product 0 [2, 3, 1]
    (P.run pcdk.startConfig w P.start).map (fun r => (P.view r.1 pcdk.startConfig, r.2)) =
      pcdk.run 4 w pcdk.startConfig :=
  product_equiv_start pcdk [2, 3, 1] (isOrder_of_check (by decide)) (req1_of_check (by decide))
    (fun _ => (req3_of_check (by decide)).on (req1_of_check (by decide)) _) 4 (by decide) w

/-! ### The neighbours have no common event, but an automaton nested in one of them does -/

/-- P = 0 nests C = 1 and D = 2; D reacts only on `e2`, but K = 3, nested in D, reacts on `e1`. -/
def gap : Sys E X String where
  ids  := [0, 1, 2, 3]
  root := 0
  aut  := fun
    | 0 => one [1, 2] .e1 "zP"
    | 1 => two [] .e1 x1 "zC"
    | 2 => two [3] .e2 x2 "zD"
    | _ => two [] .e1 x3 "zK"

/-- C and D have no common event, so the Kotlin check asks nothing about C, D and K, but in the
order P, D, C, K the outputs of C and K change places. -/
theorem gap_order_differs :
    sysOut gap allTrue = [["zC", "zK", "zP"]] ∧
    prodOut gap [2, 1, 3] allTrue = [["zK", "zC", "zP"]] := by decide

/-- The order P, C, D, K gives a wrong product too. -/
theorem gap_order_differs' : prodOut gap [1, 2, 3] allTrue ≠ sysOut gap allTrue := by decide

/-- The event version of requirement 3 is really weaker: C = 1 reacts on `e2`, D = 2 on `e1`; the
order P, C, D is allowed by `Req3Ev` and not by `Req3`. -/
def apart : Sys E X String where
  ids  := [0, 1, 2]
  root := 0
  aut  := fun
    | 0 => one [1, 2] .e1 "zP"
    | 1 => two [] .e2 x1 "zC"
    | _ => two [] .e1 x2 "zD"

theorem apart_req3Ev : Req3Ev apart [0, 1, 2] := by
  intro e
  cases e with
  | e1 =>
    refine req3On_of_check (r := fun a => a ≠ 1) (fun a ha => ?_) (by decide)
    obtain ⟨s, hs⟩ := ha
    simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
    intro h; subst h; exact hs rfl
  | e2 =>
    refine req3On_of_check (r := fun a => a = 1) (fun a ha => ?_) (by decide)
    obtain ⟨s, hs⟩ := ha
    match a, hs with
    | 0, hs => exact absurd rfl hs
    | 1, _ => rfl
    | _ + 2, hs => exact absurd rfl hs

theorem apart_not_req3 : ¬ Req3 apart [0, 1, 2] := by
  intro h
  exact absurd (h 0 (by decide) 0 1 2 ⟨[], [2], rfl, by decide⟩ (by decide) (by decide) 2
    (Under.self (by decide))) (by unfold Before; decide)

/-! ### Depth 4, several automata in one state, guards on other automata, a DAG -/

/-- A0 (0) nests [1, 4, 2] in state 0 and [4] in state 1; A1 nests [3]; A3 nests [5, 6];
A5 nests [7]; A2 nests [4]. So 4 is nested in two states of A0 and in A2 (as A4 of the slot
machine), and the way 0-1-3-5-7 has depth 4. Guards look at the states of
other automata; A7 has two transitions with priorities; A0 changes its set of nested automata. -/
def deep : Sys E X String where
  ids  := [0, 1, 2, 3, 4, 5, 6, 7]
  root := 0
  aut  := fun
    | 0 => { start := 0, states := [[1, 4, 2], [4]],
             trans := fun s e => match s, e with
               | 0, .e1 => [⟨fun _ σ => σ 7 = 2, 1, ["z0a"]⟩, ⟨fun x _ => x.1, 0, ["z0b"]⟩]
               | 1, .e2 => [⟨fun _ _ => true, 0, ["z0c"]⟩]
               | _, _  => [] }
    | 1 => two [3] .e1 (fun x σ => x.1 && σ 3 = 1) "z1"
    | 2 => two [4] .e1 (fun x σ => x.2.1 && σ 0 = 0) "z2"
    | 3 => two [5, 6] .e1 (fun _ σ => σ 6 = 1) "z3"
    | 4 => two [] .e1 (fun x σ => x.2.2 || σ 1 = 1) "z4"
    | 5 => two [7] .e1 x2 "z5"
    | 6 => two [] .e1 (fun _ σ => σ 5 = 1 && σ 4 = 0) "z6"
    | _ => { start := 0, states := [[], [], []],
             trans := fun s e => match e with
               | .e1 => [⟨fun x _ => x.1, (s + 1) % 3, ["z7a"]⟩, ⟨fun _ _ => true, 0, ["z7b", "z7c"]⟩]
               | .e2 => [] }

/-- The order 0, 2, 4, 1, 3, 6, 5, 7. In state 0 of A0 automaton 4 is listed
before 2 and is also nested in 2: it gets the event once. -/
def deepRest : List Nat := [2, 4, 1, 3, 6, 5, 7]

theorem deep_order : IsOrder deep (0 :: deepRest) := isOrder_of_check (by decide)
theorem deep_req1 : Req1 deep (0 :: deepRest) := req1_of_check (by decide)
theorem deep_req3 : Req3 deep (0 :: deepRest) := req3_of_check (by decide)

/-- All hypotheses hold together, so the main theorem really applies to this system. -/
theorem deep_equiv (w : List (Input E X)) :
    let P := deep.product 0 deepRest
    (P.run deep.startConfig w P.start).map (fun r => (P.view r.1 deep.startConfig, r.2)) =
      deep.run 8 w deep.startConfig :=
  product_equiv_start deep deepRest deep_order deep_req1 (fun _ => deep_req3.on deep_req1 _)
    8 (by decide) w

/-- The size bound for this system: at most 2^7 * 3 = 384 states. -/
example : deep.sizes (0 :: deepRest) = 384 := by decide

def deepWord : List (Input E X) :=
  [⟨.e1, true, true, false⟩, ⟨.e1, true, false, true⟩, ⟨.e2, true, true, true⟩, ⟨.e1, true, true, true⟩,
   ⟨.e1, false, true, true⟩]

#eval sysOut deep deepWord
#eval prodOut deep deepRest deepWord
#guard sysOut deep deepWord = prodOut deep deepRest deepWord

end Fsm.Examples
