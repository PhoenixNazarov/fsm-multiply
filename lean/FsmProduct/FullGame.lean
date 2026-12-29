/-
The slot machine of the paper (`GameJackpot`, five automata A0..A4) satisfies all hypotheses of the
general theorem `product_equivF`, for the orders A0, A1, A2, A3, A4 and A1, A0, A2, A3, A4.
The same for the older version with three automata (`Game`).

The systems are not typed again here: they are taken from `Concrete/Data`, where a program wrote them from
the Kotlin sources, and are translated by `ofConcrete`.

`ofConcrete` uses the functions of `Concrete/Semantics.lean` for the choice of transitions and for guards:
* the number of an automaton is its place in the list;
* the actions of a transition are its outputs and then the entry actions of the new state;
* an event declared as coming from / going to automaton `A` is an addressed event;
* the external event goes to the first automaton that declares it as an environment event.
-/
import FsmProduct.FullCheck
import Concrete.Data.GameJackpot
import Concrete.Data.Game

namespace Fsm.FullGame

open Concrete (System Valuation)

/-- An action id of automaton `A` as an output or an addressed event. -/
def toAct (S : System) (A : Concrete.Automaton) (o : Nat) : Option (Act Nat Nat) :=
  match Concrete.kindOf o A.events with
  | none           => none
  | some (.auto a) => match Concrete.indexOf a S with
    | none   => some (.out o)
    | some j => some (.send j o)
  | some _         => some (.out o)

def toTrans (S : System) (A : Concrete.Automaton) (t : Concrete.Trans) :
    Trans Valuation (Act Nat Nat) where
  guard   := fun v σ => Concrete.holdsAll S v A ((List.range S.length).map σ) t.guard
  target  := t.to
  outputs := (t.out ++ (Concrete.findState t.to A.states).enter).filterMap (toAct S A)

def toAut (S : System) (A : Concrete.Automaton) : AutA Nat Valuation Nat where
  start  := A.start
  states := (List.range (A.states.foldl (fun n s => max n (s.id + 1)) 0)).map fun s =>
    (Concrete.findState s A.states).nested.filterMap (fun a => Concrete.indexOf a S)
  trans  := fun s e => (Concrete.candidates e (Concrete.findState s A.states).trans).map (toTrans S A)

def ofConcrete (S : System) : SysA Nat Valuation Nat where
  ids  := List.range S.length
  aut  := fun i => toAut S (Concrete.automatonAt S i)
  root := 0

/-- Where an external event goes. -/
def entryOf (S : System) (e : Nat) : Option Nat := Concrete.root e S

/-- All events that matter: "any other event" (`*`), the events of the transitions and all declared names. -/
def eventsOf (S : System) : List Nat :=
  Concrete.star :: S.flatMap fun A => (A.states.flatMap fun s => s.trans.map (·.event)) ++ A.events.map (·.1)

/-- An event which is not in the list works as "any other event". -/
def repOf (S : System) (e : Nat) : Nat := if e ∈ eventsOf S then e else Concrete.star

/-! ### The translation has finitely many events -/

theorem root_lt (e : Nat) : ∀ (S : System) (r : Nat), Concrete.root e S = some r → r < S.length
  | [], r, h => by simp [Concrete.root] at h
  | A :: S, r, h => by
    simp only [Concrete.root] at h
    split at h
    · rw [← Option.some.inj h]; simp
    · split at h
      · next i hi =>
        rw [← Option.some.inj h]
        have := root_lt e S i hi
        simp; omega
      · simp at h

theorem findState_mem (s : Nat) : ∀ (l : List Concrete.State), (Concrete.findState s l).trans ≠ [] →
    Concrete.findState s l ∈ l ∧ (Concrete.findState s l).id = s
  | [], h => by simp [Concrete.findState] at h
  | q :: l, h => by
    simp only [Concrete.findState] at h ⊢
    split at h
    · next hq => exact ⟨List.mem_cons_self .., (Nat.eq_of_beq_eq_true hq).symm⟩
    · have := findState_mem s l h
      exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

theorem onEvent_nil (e : Nat) : ∀ (l : List Concrete.Trans), (∀ t ∈ l, t.event ≠ e) →
    Concrete.onEvent e l = []
  | [], _ => rfl
  | t :: l, h => by
    simp only [Concrete.onEvent]
    split
    · next ht => exact absurd (Nat.eq_of_beq_eq_true ht) (h t (List.mem_cons_self ..))
    · exact onEvent_nil e l (fun t' h' => h t' (List.mem_cons_of_mem _ h'))

theorem candidates_star (l : List Concrete.Trans) :
    Concrete.candidates Concrete.star l = Concrete.onEvent Concrete.star l := by
  unfold Concrete.candidates; split
  · rfl
  · next h => exact h.symm

theorem kindOf_mem (e : Nat) (k : Concrete.Kind) : ∀ (l : List (Nat × Concrete.Kind)),
    Concrete.kindOf e l = some k → e ∈ l.map (·.1)
  | [], h => by simp [Concrete.kindOf] at h
  | (x, k') :: l, h => by
    simp only [Concrete.kindOf] at h
    split at h
    · next hx => rw [Nat.eq_of_beq_eq_true hx]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (kindOf_mem e k l h)

theorem declared {S : System} {A : Concrete.Automaton} (hA : A ∈ S) {e : Nat} (h : e ∈ A.events.map (·.1)) :
    e ∈ eventsOf S :=
  List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨A, hA, List.mem_append_right _ h⟩)

theorem root_declared (e : Nat) : ∀ (S : System), Concrete.root e S ≠ none →
    ∃ A ∈ S, e ∈ A.events.map (·.1)
  | [], h => absurd rfl h
  | A :: S, h => by
    simp only [Concrete.root] at h
    split at h
    · next hk => exact ⟨A, List.mem_cons_self .., kindOf_mem _ _ _ hk⟩
    · have : Concrete.root e S ≠ none := by
        intro h0; rw [h0] at h; exact h rfl
      obtain ⟨A', h1, h2⟩ := root_declared e S this
      exact ⟨A', List.mem_cons_of_mem _ h1, h2⟩

theorem lt_foldl_max {s : Concrete.State} : ∀ (l : List Concrete.State) (n : Nat), (s ∈ l ∨ s.id < n) →
    s.id < l.foldl (fun n s => max n (s.id + 1)) n
  | [], n, h => by simpa using h
  | q :: l, n, h => by
    refine lt_foldl_max l _ ?_
    rcases h with h | h
    · rcases List.mem_cons.1 h with h | h
      · subst h; exact Or.inr (by show s.id < max n (s.id + 1); omega)
      · exact Or.inl h
    · exact Or.inr (by show s.id < max n (q.id + 1); omega)

theorem automatonAt_mem : ∀ (S : System) (i : Nat), i < S.length → Concrete.automatonAt S i ∈ S
  | A :: S, 0, _ => List.mem_cons_self ..
  | A :: S, i + 1, h => List.mem_cons_of_mem _ (automatonAt_mem S i (by simpa using h))

theorem covers (S : System) : Covers (ofConcrete S) (entryOf S) (eventsOf S) (repOf S) where
  states := by
    intro a ha s e h
    have hc : (Concrete.findState s (Concrete.automatonAt S a).states).trans ≠ [] := by
      intro h0; apply h
      show List.map _ (Concrete.candidates _ _) = []
      rw [h0]; rfl
    obtain ⟨h1, h2⟩ := findState_mem s _ hc
    show s < ((List.range _).map _).length
    rw [List.length_map, List.length_range]
    have := lt_foldl_max (Concrete.automatonAt S a).states 0 (Or.inl h1)
    rwa [h2] at this
  same := by
    intro a ha s e
    show List.map _ (Concrete.candidates e _) = List.map _ (Concrete.candidates (repOf S e) _)
    unfold repOf
    split
    · rfl
    · next he =>
      congr 1
      rw [candidates_star]
      have : Concrete.onEvent e (Concrete.findState s (Concrete.automatonAt S a).states).trans = [] := by
        refine onEvent_nil e _ (fun t ht hte => he ?_)
        obtain ⟨h1, _⟩ := findState_mem s _ (List.ne_nil_of_mem ht)
        have hA := automatonAt_mem S a (by simpa [ofConcrete] using ha)
        refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, hA, List.mem_append_left _ ?_⟩)
        exact List.mem_flatMap.2 ⟨_, h1, List.mem_map.2 ⟨t, ht, hte⟩⟩
      unfold Concrete.candidates; rw [this]
  mem := by
    intro e; unfold repOf; split
    · assumption
    · exact List.mem_cons_self ..
  ext := by
    intro e h
    obtain ⟨A, hA, he⟩ := root_declared e S h
    exact if_pos (declared hA he)
  sent := by
    rintro a ha e x e' ⟨s, t, ht, hx⟩
    obtain ⟨t', _, rfl⟩ := List.mem_map.1 (show t ∈ List.map _ _ from ht)
    obtain ⟨o, _, ho⟩ := List.mem_filterMap.1 (show _ ∈ List.filterMap _ _ from hx)
    have hA := automatonAt_mem S a (by simpa [ofConcrete] using ha)
    have hoe : ∃ k, Concrete.kindOf o (Concrete.automatonAt S a).events = some k ∧ o = e' := by
      unfold toAct at ho
      split at ho
      · simp at ho
      · next hk =>
        split at ho
        · simp at ho
        · simp only [Option.some.injEq, Act.send.injEq] at ho; exact ⟨_, hk, ho.2⟩
      · simp at ho
    obtain ⟨k, hk, rfl⟩ := hoe
    exact if_pos (declared hA (kindOf_mem _ _ _ hk))

theorem entry_ids (S : System) (e r : Nat) (h : entryOf S e = some r) : r ∈ (ofConcrete S).ids :=
  List.mem_range.2 (root_lt e S r h)

/-- For any system from `Concrete/Data`: one check is enough. -/
theorem equiv_of_check (S : System) (a b : Nat) (rest : List Nat)
    (h : fullCheck (ofConcrete S) (entryOf S) (eventsOf S) a b rest = true)
    (depth : Nat) (hdepth : S.length + 4 ≤ depth) (w : List (Input Nat Valuation)) :
    let N := ofConcrete S
    let P := N.productF depth a b rest
    (P.run (entryOf S) N.startConfig w P.start).map (fun r => (P.view r.1 N.startConfig, r.2)) =
      N.runF (entryOf S) depth w N.startConfig :=
  equiv_of_fullCheck _ _ (eventsOf S) (repOf S) (covers S) (entry_ids S) a b rest h depth
    (by simpa [ofConcrete] using hdepth) w

/-! ### The slot machine -/

/-- GameJackpot, order A0, A1, A2, A3, A4: the product equals the system on all words. -/
theorem jackpot_equiv (w : List (Input Nat Valuation)) :
    let N := ofConcrete Concrete.GameJackpot.sys
    let P := N.productF 9 0 1 [2, 3, 4]
    (P.run (entryOf Concrete.GameJackpot.sys) N.startConfig w P.start).map
        (fun r => (P.view r.1 N.startConfig, r.2)) =
      N.runF (entryOf Concrete.GameJackpot.sys) 9 w N.startConfig :=
  equiv_of_check _ 0 1 [2, 3, 4] (by decide +kernel) 9 (by decide) w

/-- GameJackpot, order A1, A0, A2, A3, A4. -/
theorem jackpot_equiv' (w : List (Input Nat Valuation)) :
    let N := ofConcrete Concrete.GameJackpot.sys
    let P := N.productF 9 1 0 [2, 3, 4]
    (P.run (entryOf Concrete.GameJackpot.sys) N.startConfig w P.start).map
        (fun r => (P.view r.1 N.startConfig, r.2)) =
      N.runF (entryOf Concrete.GameJackpot.sys) 9 w N.startConfig :=
  equiv_of_check _ 1 0 [2, 3, 4] (by decide +kernel) 9 (by decide) w

/-- The older slot machine with A0, A1, A2. -/
theorem game_equiv (w : List (Input Nat Valuation)) :
    let N := ofConcrete Concrete.Game.sys
    let P := N.productF 7 0 1 [2]
    (P.run (entryOf Concrete.Game.sys) N.startConfig w P.start).map
        (fun r => (P.view r.1 N.startConfig, r.2)) =
      N.runF (entryOf Concrete.Game.sys) 7 w N.startConfig :=
  equiv_of_check _ 0 1 [2] (by decide +kernel) 7 (by decide) w

/-- A wrong order is refused: A3 before A2 breaks requirement 3 (on e05 A3 must react first). -/
example : fullCheck (ofConcrete Concrete.GameJackpot.sys) (entryOf Concrete.GameJackpot.sys)
    (eventsOf Concrete.GameJackpot.sys) 0 1 [3, 2, 4] = false := by decide +kernel

/-! ### A run: a coin, a game with a jackpot, payout. Numbers of outputs are explained in `Concrete/Data` -/

def yes : Valuation := fun _ => true
/-- x01 (event 32, condition 16) is false, the others are true. -/
def noWin : Valuation := fun c => c != 16

def play : List (Input Nat Valuation) :=
  [⟨56, yes⟩, ⟨6, yes⟩, ⟨6, yes⟩, ⟨80, yes⟩, ⟨78, yes⟩, ⟨12, yes⟩, ⟨12, yes⟩, ⟨14, yes⟩, ⟨14, noWin⟩, ⟨56, yes⟩,
   ⟨8, yes⟩]

def sysOut : List (List Nat) :=
  ((ofConcrete Concrete.GameJackpot.sys).runF (entryOf Concrete.GameJackpot.sys) 9 play
    (ofConcrete Concrete.GameJackpot.sys).startConfig).map (·.2)
def prodOut (a b : Nat) : List (List Nat) :=
  let P := (ofConcrete Concrete.GameJackpot.sys).productF 9 a b [2, 3, 4]
  (P.run (entryOf Concrete.GameJackpot.sys) (ofConcrete Concrete.GameJackpot.sys).startConfig play P.start).map (·.2)

#eval sysOut
#guard prodOut 0 1 = sysOut
#guard prodOut 1 0 = sysOut
#guard Concrete.outputs Concrete.GameJackpot.sys 9 (play.map fun i => (i.event, i.env)) = some sysOut

end Fsm.FullGame
