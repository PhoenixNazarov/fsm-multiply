/-
The size of the product.

If every automaton starts in one of its states and every transition leads to one of its
states, then the product has at most  n1 * n2 * ... * nk  reachable states, where `ni` is the
number of states of the i-th automaton (`product_size`).

Not covered: the number of transitions of the product. In the Kotlin program guards are
texts and the number of transitions depends on how they are split and simplified.
-/
import FsmProduct.Main

namespace Fsm

variable {Ev Env Out : Type}

/-- The automaton never leaves its table of states. -/
structure Automaton.InRange (m : Automaton Ev Env Out) : Prop where
  start  : m.start < m.states.length
  target : ∀ s e, ∀ t ∈ m.trans s e, t.target < m.states.length

/-- States of the product that can be reached from the start by some inputs. The states of the
automata outside of the product may be any at every step. -/
inductive Open.Reachable (P : Open Ev Env Out) : P.State → Prop
  | start : P.Reachable P.start
  | step {s} (ext i) : P.Reachable s → P.Reachable (P.step ext s i).1

theorem react_lt {m : Automaton Ev Env Out} (hm : m.InRange) (i : Input Ev Env) {s : Nat}
    (hs : s < m.states.length) (σ : Config) : (m.react i s σ).1 < m.states.length := by
  unfold Automaton.react Automaton.find
  split
  · exact hs
  · next t h => exact hm.target s i.event t (List.mem_of_find?_eq_some h)

/-- `P.all` has the start state and is closed under steps. -/
structure Open.AllOk (P : Open Ev Env Out) : Prop where
  start : P.start ∈ P.all
  step  : ∀ ext s i, s ∈ P.all → (P.step ext s i).1 ∈ P.all

theorem allOk_single (a : Nat) (m : Automaton Ev Env Out) (hm : m.InRange) :
    (Open.single a m).AllOk where
  start := List.mem_range.2 hm.start
  step := fun _ _ i hs => List.mem_range.2 (react_lt hm i (List.mem_range.1 hs) _)

theorem mem_all_mul (P : Open Ev Env Out) (x : Nat) (m : Automaton Ev Env Out)
    (s : P.State × Nat) : s ∈ (P.mul x m).all ↔ s.1 ∈ P.all ∧ s.2 < m.states.length := by
  obtain ⟨p, q⟩ := s
  show (p, q) ∈ P.all.flatMap _ ↔ _
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨p', hp, q', hq, rfl, rfl⟩; exact ⟨hp, hq⟩
  · rintro ⟨hp, hq⟩; exact ⟨p, hp, q, hq, rfl, rfl⟩

theorem allOk_mul (P : Open Ev Env Out) (hP : P.AllOk) (x : Nat) (m : Automaton Ev Env Out)
    (hm : m.InRange) : (P.mul x m).AllOk where
  start := (mem_all_mul P x m _).2 ⟨hP.start, hm.start⟩
  step := fun ext s i hs => by
    have hs' := (mem_all_mul P x m s).1 hs
    refine (mem_all_mul P x m _).2 ⟨hP.step _ _ i hs'.1, ?_⟩
    show (if x ∈ P.nested s.1 then m.react i s.2 (P.view s.1 (upd ext x s.2)) else (s.2, [])).1 < _
    split
    · exact react_lt hm i hs'.2 _
    · exact hs'.2

/-- The product of the numbers of states of the automata of the list. -/
def Sys.sizes (S : Sys Ev Env Out) (l : List Nat) : Nat :=
  l.foldl (fun n a => n * (S.aut a).states.length) 1

theorem all_length_mul (P : Open Ev Env Out) (x : Nat) (m : Automaton Ev Env Out) :
    (P.mul x m).all.length = P.all.length * m.states.length := by
  show (P.all.flatMap (fun p => (List.range m.states.length).map (fun q => (p, q)))).length = _
  induction P.all with
  | nil => simp
  | cons p l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul]
    simp [Nat.add_comm]

theorem product_all (S : Sys Ev Env Out) (a : Nat) (rest : List Nat)
    (hr : ∀ b ∈ a :: rest, (S.aut b).InRange) :
    (S.product a rest).AllOk ∧ (S.product a rest).all.length = S.sizes (a :: rest) := by
  have key : ∀ (todo : List Nat) (P : Open Ev Env Out) (n : Nat), (∀ b ∈ todo, (S.aut b).InRange) →
      P.AllOk → P.all.length = n →
      (todo.foldl (fun P x => P.mul x (S.aut x)) P).AllOk ∧
      (todo.foldl (fun P x => P.mul x (S.aut x)) P).all.length =
        todo.foldl (fun n a => n * (S.aut a).states.length) n := by
    intro todo
    induction todo with
    | nil => intro P n _ h1 h2; exact ⟨h1, h2⟩
    | cons x todo ih =>
      intro P n hb h1 h2
      refine ih _ _ (fun b h => hb b (List.mem_cons_of_mem _ h))
        (allOk_mul P h1 x _ (hb x (List.mem_cons_self ..))) ?_
      rw [all_length_mul, h2]
  refine key rest (Open.single a (S.aut a)) _ (fun b h => hr b (List.mem_cons_of_mem _ h))
    (allOk_single a _ (hr a (List.mem_cons_self ..))) ?_
  simp [Open.single]

/-- Any list of different reachable states of the product has at most `n1 * n2 * ... * nk` members. -/
theorem product_size (S : Sys Ev Env Out) (a : Nat) (rest : List Nat)
    (hr : ∀ b ∈ a :: rest, (S.aut b).InRange)
    (l : List (S.product a rest).State) (hl : l.Nodup)
    (hreach : ∀ s ∈ l, (S.product a rest).Reachable s) :
    l.length ≤ S.sizes (a :: rest) := by
  obtain ⟨hall, hlen⟩ := product_all S a rest hr
  rw [← hlen]
  refine length_le_of_nodup _ _ hl (fun s hs => ?_)
  have h := hreach s hs
  clear hs
  induction h with
  | start => exact hall.start
  | step ext i _ ih => exact hall.step ext _ i ih

end Fsm
