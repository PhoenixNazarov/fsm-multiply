/-
Small systems with addressed events. They show that the hypotheses of `product_equivA` hold for
real systems, that the definitions compute, and that requirement 2 is needed.
-/
import FsmProduct.AddrMain
import FsmProduct.Check

namespace Fsm.AddrExamples

inductive E | e1 | e2
  deriving DecidableEq

abbrev X := Bool × Bool

/-- An automaton with two states and the same nested automata in both: on the events `evs`, if the
guard `g` holds, it goes to the other state and does the actions `l`. -/
def tog (nested : List Nat) (evs : List E) (g : X → Config → Bool) (l : List (Act E String)) :
    AutA E X String where
  start  := 0
  states := [nested, nested]
  trans  := fun s e => if e ∈ evs then [⟨g, 1 - s, l⟩] else []

def yes : X → Config → Bool := fun _ _ => true

/-- Whom such an automaton can address. -/
theorem tog_sends {S : SysA E X String} {a x : Nat} {n evs g l} (ha : S.aut a = tog n evs g l)
    (h : S.Sends a x) : ∃ e', Act.send x e' ∈ l := by
  obtain ⟨s, e, t, ht, e', hx⟩ := h
  rw [ha] at ht
  simp only [tog] at ht
  split at ht
  · rw [List.mem_singleton.1 ht] at hx; exact ⟨e', hx⟩
  · simp at ht

def sysOut (S : SysA E X String) (w : List (Input E X)) : List (List String) :=
  (S.runA S.ids.length w S.startConfig).map (·.2)
def prodOut (S : SysA E X String) (rest : List Nat) (w : List (Input E X)) : List (List String) :=
  ((S.productA S.root rest).run S.startConfig w (S.productA S.root rest).frame.start).map (·.2)

/-! ### An addressed event is seen by the next automaton in the same step -/

/-- P = 0 nests C = 1 and D = 2. C sends `e2` to X = 3. D reacts only when X is in state 1. -/
def seen : SysA E X String where
  ids  := [0, 1, 2, 3]
  root := 0
  aut  := fun
    | 0 => tog [1, 2] [.e1] yes [.out "zP"]
    | 1 => tog [] [.e1] yes [.out "zC", .send 3 .e2]
    | 2 => tog [] [.e1] (fun _ σ => σ 3 = 1) [.out "zD"]
    | _ => tog [] [.e2] yes [.out "zX"]

/-- The product in the order P, D, C, X gives the outputs of the system. (The Kotlin multiplier of today
gives zC, zP, zX here: it checks the guard of D before the event and puts zX to the end.) -/
theorem seen_same : sysOut seen [⟨.e1, true, true⟩] = [["zC", "zX", "zD", "zP"]] ∧
    prodOut seen [2, 1, 3] [⟨.e1, true, true⟩] = [["zC", "zX", "zD", "zP"]] := by decide

/-- Requirement 2 is needed: in the order P, D, X, C the receiver X is multiplied before the
sender C, and the reaction of X is lost. -/
theorem req2_needed : prodOut seen [2, 3, 1] [⟨.e1, true, true⟩] = [["zC", "zP"]] := by decide

/-! ### A bigger example: sends to several automata, nested delivery of depth 3 -/

/-- 0 nests [1, 2]; 2 nests [7]; 3 nests [5, 4]; 4 nests [6].
0 sends two events to 3 and gives an output after them; 1 sends to 3; 2 sends to 4.
An event for 3 goes also to 5, 4, 6. Guards look at the states of receivers. -/
def big : SysA E X String where
  ids  := [0, 1, 2, 3, 4, 5, 6, 7]
  root := 0
  aut  := fun
    | 0 => tog [1, 2] [.e1] (fun x σ => x.1 || σ 3 = 1)
             [.out "z0a", .send 3 .e2, .send 3 .e1, .out "z0b"]
    | 1 => tog [] [.e1] (fun x _ => x.2) [.send 3 .e2, .out "z1"]
    | 2 => tog [7] [.e1] (fun _ σ => σ 3 = 1) [.out "z2", .send 4 .e1]
    | 3 => tog [5, 4] [.e1, .e2] (fun x σ => x.1 || σ 0 = 1) [.out "z3"]
    | 4 => tog [6] [.e1, .e2] (fun _ σ => σ 3 = 1) [.out "z4"]
    | 5 => tog [] [.e2] (fun _ σ => σ 6 = 0) [.out "z5"]
    | 6 => tog [] [.e1] yes [.out "z6"]
    | _ => tog [] [.e1] yes [.out "z7"]

def bigRest : List Nat := [2, 7, 1, 3, 4, 6, 5]

/-- All pairs (sender, receiver) of the big example. -/
theorem big_sends {a x : Nat} (h : big.Sends a x) (ha : a ∈ big.ids) :
    (a = 0 ∧ x = 3) ∨ (a = 1 ∧ x = 3) ∨ (a = 2 ∧ x = 4) := by
  simp only [big, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (obtain ⟨e', h⟩ := tog_sends rfl h; simp at h) <;>
    first | (simp [h]; done) | (rcases h with h | h <;> simp [h])

theorem big_order : IsOrder big (0 :: bigRest) := isOrder_of_check (by decide)
theorem big_req1 : Req1 big (0 :: bigRest) := req1_of_check (by decide)
theorem big_req3 : Req3 big (0 :: bigRest) := req3_of_check (by decide)

theorem big_req2 : Req2 big (0 :: bigRest) := by
  intro a ha x _ h
  rcases big_sends h ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (unfold Before; decide)

/-- In `big` nested lists do not depend on the state. -/
theorem big_nested (p s : Nat) : (big.aut p).nested s = (big.aut p).nested 0 ∨
    (big.aut p).nested s = [] := by
  have h : ∀ n evs g l, (tog n evs g l).nested s = (tog n evs g l).nested 0 ∨
      (tog n evs g l).nested s = [] := by
    intro n evs g l
    match s with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inl rfl
    | _ + 2 => exact Or.inr rfl
  unfold big; dsimp only
  split <;> exact h _ _ _ _

theorem big_tree : ReceiverTree big := by
  -- everything below 3 or 4 is in this list
  have hall : ∀ r, r = 3 ∨ r = 4 → ∀ p, Below big r p → p ∈ [3, 4, 5, 6] := by
    intro r hr p hp
    exact below_mem (l := [3, 4, 5, 6]) (by decide) hp (by rcases hr with rfl | rfl <;> decide)
  have hnd : ∀ p ∈ [3, 4, 5, 6], ((big.aut p).nested 0).Nodup := by decide
  have hun : ∀ p ∈ [3, 4, 5, 6], ∀ q ∈ [3, 4, 5, 6], ∀ c ∈ (big.aut p).nested 0,
      c ∈ (big.aut q).nested 0 → p = q := by decide
  intro a ha r _ hs
  have hr : r = 3 ∨ r = 4 := by
    rcases big_sends hs ha with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  refine ⟨fun p hp s => ?_, fun p q hp hq s s' c _ hc hc' => ?_⟩
  · rcases big_nested p s with h | h <;> rw [h]
    · exact hnd p (hall r hr p hp)
    · exact List.nodup_nil
  · have h1 : c ∈ (big.aut p).nested 0 := by
      rcases big_nested p s with h | h <;> rw [h] at hc
      · exact hc
      · exact absurd hc (by simp)
    have h2 : c ∈ (big.aut q).nested 0 := by
      rcases big_nested q s' with h | h <;> rw [h] at hc'
      · exact hc'
      · exact absurd hc' (by simp)
    exact hun p (hall r hr p hp) q (hall r hr q hq) c h1 h2

/-- All hypotheses hold together: the main theorem of stage 2 really applies to this system. -/
theorem big_equiv (w : List (Input E X)) :
    let P := big.productA 0 bigRest
    (P.run big.startConfig w P.frame.start).map (fun r => (P.frame.view r.1 big.startConfig, r.2)) =
      big.runA 8 w big.startConfig :=
  product_equivA_start big bigRest big_order big_req1 big_req2 big_req3 big_tree 8 (by decide) w

def bigWord : List (Input E X) :=
  [⟨.e1, true, true⟩, ⟨.e1, true, false⟩, ⟨.e1, false, true⟩, ⟨.e2, true, true⟩, ⟨.e1, true, true⟩]

#eval sysOut big bigWord
#eval prodOut big bigRest bigWord
#guard sysOut big bigWord = prodOut big bigRest bigWord

end Fsm.AddrExamples
