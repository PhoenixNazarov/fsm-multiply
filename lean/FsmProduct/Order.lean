/-
The order in which a system visits its automata, and the requirements on the
order of multiplication.

Proved here:
* `Sys.visit_order` : one step of the system = the automata of the list
  `S.visitOrder σ` react one after another;
* `visitOrder_eq`   : if the multiplication order satisfies requirements 1 and 3, then in
  EVERY state this list is the multiplication order read backwards, restricted
  to the active automata;
* `visitOrder_eq_on`: the same for a weaker requirement 3 that looks only at the automata
  which react on the event of this step.
-/
import FsmProduct.Basic

namespace Fsm

variable {Ev Env Out : Type}

/-! ### Requirements -/

/-- `a` stands before `b` in the list `ord`. -/
def Before (ord : List Nat) (a b : Nat) : Prop := ord.idxOf a < ord.idxOf b

/-- `x` is listed earlier than `y` in the list `l`. -/
def Earlier (l : List Nat) (x y : Nat) : Prop := ∃ l1 l2, l = l1 ++ x :: l2 ∧ y ∈ l2

/-- `d` is `y` itself, or is nested in `y` at some depth (in any states), and the way
from `y` to `d` does not go through `x`. -/
inductive Under (S : Sys Ev Env Out) (x : Nat) : Nat → Nat → Prop
  | self {y} : y ≠ x → Under S x y y
  | deeper {y s c d} : y ≠ x → c ∈ (S.aut y).nested s → c ∈ S.ids → Under S x c d → Under S x y d

/-- Requirement 1: a nested automaton is multiplied after its parent. -/
def Req1 (S : Sys Ev Env Out) (ord : List Nat) : Prop :=
  ∀ p ∈ S.ids, ∀ s, ∀ c ∈ (S.aut p).nested s, c ∈ S.ids → Before ord p c

/-- Requirement 3: if `x` and `y` are nested in one state and `x` is listed earlier, then
`x` is multiplied later than `y` and later than everything nested in `y` at any depth. -/
def Req3 (S : Sys Ev Env Out) (ord : List Nat) : Prop :=
  ∀ p ∈ S.ids, ∀ s, ∀ x y, Earlier ((S.aut p).nested s) x y → x ∈ S.ids → y ∈ S.ids →
    ∀ d, Under S x y d → Before ord d x

/-- `d` is `y` itself or is nested in `y` at some depth (in any states). -/
inductive Below (S : Sys Ev Env Out) : Nat → Nat → Prop
  | self {y} : Below S y y
  | deeper {y s c d} : c ∈ (S.aut y).nested s → c ∈ S.ids → Below S c d → Below S y d

/-- Requirement 3 only for the automata of the set `R`: if `x` and `y` are nested in one state
and `x` is listed earlier, `u` is `x` or is nested in it, `d` is `y` or is nested in it (by a way
that does not go through `x` or `u`), and both `u` and `d` are in `R`, then `u` is multiplied
later than `d`. -/
def Req3On (S : Sys Ev Env Out) (ord : List Nat) (R : Nat → Prop) : Prop :=
  ∀ p ∈ S.ids, ∀ s, ∀ x y, Earlier ((S.aut p).nested s) x y → x ∈ S.ids → y ∈ S.ids →
    ∀ u d, Below S x u → Under S x y d → Under S u y d → R u → R d → Before ord d u

/-- The automaton has a transition on `e` in some state. -/
def Automaton.ReactsOn (m : Automaton Ev Env Out) (e : Ev) : Prop := ∃ s, m.trans s e ≠ []

/-- Requirement 3 by events: it is asked only for pairs of automata that react on a common event. -/
def Req3Ev (S : Sys Ev Env Out) (ord : List Nat) : Prop :=
  ∀ e, Req3On S ord (fun a => (S.aut a).ReactsOn e)

/-- `ord` lists every automaton of the system exactly once. -/
def IsOrder (S : Sys Ev Env Out) (ord : List Nat) : Prop :=
  ord.Nodup ∧ ∀ a, a ∈ ord ↔ a ∈ S.ids

/-- `a` is active in `σ`: it is the root or is nested in the current state of an active one. -/
inductive Active (S : Sys Ev Env Out) (σ : Config) : Nat → Prop
  | root : Active S σ S.root
  | nested {p c} : Active S σ p → c ∈ S.nest σ p → Active S σ c

/-! ### The visiting order -/

/-- Depth-first walk: `(D, N)` = (who already got the event, who already reacted). -/
def walk (nest : Nat → List Nat) : Nat → List Nat × List Nat → Nat → List Nat × List Nat
  | 0,     p, _ => p
  | f + 1, p, a =>
    if a ∈ p.1 then p
    else
      let r := (nest a).foldl (walk nest f) (a :: p.1, p.2)
      (r.1, r.2 ++ [a])

/-- The list of automata that react in one step of the system, first to last. -/
def Sys.visitOrder (S : Sys Ev Env Out) (depth : Nat) (σ : Config) : List Nat :=
  (walk (S.nest σ) depth ([], []) S.root).2

/-- The automata of the list react one after another. -/
def Sys.fireAll (S : Sys Ev Env Out) (i : Input Ev Env) (l : List Nat) (r : Config × List Out) :
    Config × List Out :=
  l.foldl (fun r a =>
    let q := (S.aut a).react i (r.1 a) r.1
    (upd r.1 a q.1, r.2 ++ q.2)) r

theorem upd_same (σ : Config) (a s : Nat) : upd σ a s a = s := by simp [upd]
theorem upd_other (σ : Config) {a b : Nat} (s : Nat) (h : b ≠ a) : upd σ a s b = σ b := by
  simp [upd, h]

theorem fireAll_append (S : Sys Ev Env Out) (i) (l1 l2 : List Nat) (r) :
    S.fireAll i (l1 ++ l2) r = S.fireAll i l2 (S.fireAll i l1 r) := by
  simp [Sys.fireAll, List.foldl_append]

theorem fireAll_other (S : Sys Ev Env Out) (i) (l : List Nat) (r) (b : Nat) (h : b ∉ l) :
    (S.fireAll i l r).1 b = r.1 b := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at h
    have := ih (upd r.1 a ((S.aut a).react i (r.1 a) r.1).1, r.2 ++ ((S.aut a).react i (r.1 a) r.1).2) h.2
    simp only [Sys.fireAll, List.foldl_cons] at this ⊢
    rw [this]; exact upd_other _ _ h.1

/-- Link between the real step (`visit`) and the walk that only collects numbers. -/
structure Sync (S : Sys Ev Env Out) (i : Input Ev Env) (σ0 : Config) (o0 : List Out)
    (st : St Out) (p : List Nat × List Nat) : Prop where
  done : st.done = p.1
  sub  : ∀ a ∈ p.2, a ∈ p.1
  res  : (st.σ, st.out) = S.fireAll i p.2 (σ0, o0)

theorem visit_sync (S : Sys Ev Env Out) (i : Input Ev Env) (σ0 : Config) (o0 : List Out) (f : Nat) :
    ∀ (a : Nat) (st : St Out) (p : List Nat × List Nat), Sync S i σ0 o0 st p →
      Sync S i σ0 o0 (S.visit i f st a) (walk (S.nest σ0) f p a) ∧
      (∀ x ∈ p.1, x ∈ (walk (S.nest σ0) f p a).1) := by
  induction f with
  | zero => intro a st p h; exact ⟨h, fun _ hx => hx⟩
  | succ f ih =>
    intro a st p h
    have fold : ∀ (l : List Nat) (st : St Out) (p : List Nat × List Nat), Sync S i σ0 o0 st p →
        Sync S i σ0 o0 (l.foldl (S.visit i f) st) (l.foldl (walk (S.nest σ0) f) p) ∧
        (∀ x ∈ p.1, x ∈ (l.foldl (walk (S.nest σ0) f) p).1) := by
      intro l
      induction l with
      | nil => intro st p h; exact ⟨h, fun _ hx => hx⟩
      | cons b l ihl =>
        intro st p h
        have h1 := ih b st p h
        have h2 := ihl _ _ h1.1
        exact ⟨h2.1, fun x hx => h2.2 x (h1.2 x hx)⟩
    by_cases ha : a ∈ p.1
    · have : a ∈ st.done := by rw [h.done]; exact ha
      simp only [Sys.visit, walk, ha, this, if_true]
      exact ⟨h, fun _ hx => hx⟩
    · have hd : a ∉ st.done := by rw [h.done]; exact ha
      have hσ : st.σ a = σ0 a := by
        have h1 := congrArg Prod.fst h.res
        simp only at h1
        rw [h1]
        exact fireAll_other S i p.2 _ a (fun hh => ha (h.sub a hh))
      have hn : S.nest st.σ a = S.nest σ0 a := by simp [Sys.nest, hσ]
      simp only [Sys.visit, walk, ha, hd, if_false, hn]
      have h0 : Sync S i σ0 o0 { st with done := a :: st.done } (a :: p.1, p.2) :=
        ⟨by simp [h.done], fun x hx => List.mem_cons_of_mem _ (h.sub x hx), h.res⟩
      have h1 := fold (S.nest σ0 a) _ _ h0
      refine ⟨⟨h1.1.done, ?_, ?_⟩, fun x hx => h1.2 x (List.mem_cons_of_mem _ hx)⟩
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact h1.1.sub x hx
        · rw [List.mem_singleton.1 hx]; exact h1.2 a (List.mem_cons_self ..)
      · rw [fireAll_append, ← h1.1.res]
        rfl

/-- One step of the system = the automata of the visiting order react one after another. -/
theorem Sys.visit_order (S : Sys Ev Env Out) (depth : Nat) (i : Input Ev Env) (σ : Config) :
    S.step depth i σ = S.fireAll i (S.visitOrder depth σ) (σ, []) :=
  (visit_sync S i σ [] depth S.root ⟨σ, [], []⟩ ([], [])
    ⟨rfl, fun _ h => h, rfl⟩).1.res

/-! ### Requirements 1 and 3 fix the visiting order -/

theorem mem_nest {S : Sys Ev Env Out} {σ : Config} {a b : Nat} :
    b ∈ S.nest σ a ↔ b ∈ (S.aut a).nested (σ a) ∧ b ∈ S.ids := by
  simp [Sys.nest]

theorem Earlier.of_filter {p : Nat → Bool} {l : List Nat} {x y : Nat}
    (h : Earlier (l.filter p) x y) : Earlier l x y := by
  induction l with
  | nil => obtain ⟨l1, l2, h, _⟩ := h; simp at h
  | cons a l ih =>
    obtain ⟨l1, l2, h, hy⟩ := h
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp] at h
      cases l1 with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        refine ⟨[], l, by simp [h.1], ?_⟩
        rw [← h.2] at hy
        exact (List.mem_filter.1 hy).1
      | cons b l1 =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨k1, k2, hk, hy'⟩ := ih ⟨l1, l2, h.2, hy⟩
        exact ⟨a :: k1, k2, by simp [hk], hy'⟩
    · rw [List.filter_cons_of_neg hp] at h
      obtain ⟨k1, k2, hk, hy'⟩ := ih ⟨l1, l2, h, hy⟩
      exact ⟨a :: k1, k2, by simp [hk], hy'⟩

/-- Everything nested in `y` is multiplied later than `y`. -/
theorem Below.le {S : Sys Ev Env Out} {ord : List Nat} (h1 : Req1 S ord) {y d : Nat}
    (hy : y ∈ S.ids) (h : Below S y d) : ord.idxOf y ≤ ord.idxOf d := by
  induction h with
  | self => exact Nat.le_refl _
  | deeper hc hi _ ih => exact Nat.le_of_lt (Nat.lt_of_lt_of_le (h1 _ hy _ _ hc hi) (ih hi))

/-- Requirements 1 and 3 imply requirement 3 for any set of automata. -/
theorem Req3.on {S : Sys Ev Env Out} {ord : List Nat} (h1 : Req1 S ord) (h3 : Req3 S ord)
    (R : Nat → Prop) : Req3On S ord R :=
  fun p hp s x y he hx hy _ d hu hd _ _ _ =>
    Nat.lt_of_lt_of_le (h3 p hp s x y he hx hy d hd) (hu.le h1 hx)

/-- Facts about a part of the walk that starts with `(D, N)` and gives `(D', N')`;
`Q` describes the automata that react in this part; `R` is the set for which the order matters. -/
structure WalkOk (S : Sys Ev Env Out) (σ : Config) (ord : List Nat)
    (R Q : Nat → Prop) (p p' : List Nat × List Nat) : Prop where
  new    : ∃ N, p'.2 = p.2 ++ N ∧ (∀ d ∈ N, Q d) ∧
             N.Pairwise (fun a b => R a → R b → ord.idxOf b < ord.idxOf a) ∧
             (∀ d, d ∈ p'.1 ↔ d ∈ p.1 ∨ d ∈ N) ∧
             (∀ d ∈ N, ∀ c ∈ S.nest σ d, c ∈ p'.1)

/-- `d` is reached from `a` by a way that avoids all of `D`. -/
def Fresh (S : Sys Ev Env Out) (D : List Nat) (a d : Nat) : Prop := ∀ x ∈ D, Under S x a d

theorem walk_ok (S : Sys Ev Env Out) (σ : Config) (ord : List Nat)
    (R : Nat → Prop) (h1 : Req1 S ord) (h3 : Req3On S ord R)
    (hlen : ∀ a ∈ S.ids, ord.idxOf a < ord.length) (f : Nat) :
    ∀ (a : Nat) (p : List Nat × List Nat), a ∈ S.ids → ord.length ≤ f + ord.idxOf a →
      WalkOk S σ ord R (fun d => Below S a d ∧ Fresh S p.1 a d)
        p (walk (S.nest σ) f p a) ∧ a ∈ (walk (S.nest σ) f p a).1 := by
  induction f with
  | zero => intro a p ha hf; have := hlen a ha; omega
  | succ f ih =>
    intro a p ha hf
    by_cases hd : a ∈ p.1
    · simp only [walk, hd, if_true]
      exact ⟨⟨[], by simp⟩, trivial⟩
    simp only [walk, hd, if_false]
    -- the children: every new automaton is under some child
    have fold : ∀ (l pre : List Nat) (q : List Nat × List Nat),
        S.nest σ a = pre ++ l → (∀ c ∈ pre, c ∈ q.1) → 
        WalkOk S σ ord R (fun d => ∃ c ∈ l, Below S c d ∧ Fresh S q.1 c d) q
          (l.foldl (walk (S.nest σ) f) q) ∧ (∀ c ∈ l, c ∈ (l.foldl (walk (S.nest σ) f) q).1) := by
      intro l
      induction l with
      | nil => intro pre q _ _; exact ⟨⟨[], by simp⟩, by simp⟩
      | cons c l ihl =>
        intro pre q hl hpre
        have hc : c ∈ S.nest σ a := by rw [hl]; simp
        have hci := (mem_nest.1 hc).2
        have hlt : Before ord a c := h1 a ha _ c (mem_nest.1 hc).1 hci
        obtain ⟨⟨N1, e1, q1, s1, m1, n1⟩, k1⟩ := ih c q hci (by unfold Before at hlt; omega)
        obtain ⟨⟨N2, e2, q2, s2, m2, n2⟩, k2⟩ :=
          ihl (pre ++ [c]) (walk (S.nest σ) f q c) (by simp [hl]) (by
            intro x hx
            rcases List.mem_append.1 hx with hx | hx
            · exact (m1 x).2 (Or.inl (hpre x hx))
            · rw [List.mem_singleton.1 hx]; exact k1)
        refine ⟨⟨N1 ++ N2, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · simp only [List.foldl_cons]; rw [e2, e1, List.append_assoc]
        · intro d hd
          rcases List.mem_append.1 hd with hd | hd
          · exact ⟨c, List.mem_cons_self .., q1 d hd⟩
          · obtain ⟨c', hc', hle, hfr⟩ := q2 d hd
            exact ⟨c', List.mem_cons_of_mem _ hc', hle, fun x hx => hfr x ((m1 x).2 (Or.inl hx))⟩
        · refine List.pairwise_append.2 ⟨s1, s2, ?_⟩
          intro u hu d hd hRu hRd
          obtain ⟨c', hc', _, hfr⟩ := q2 d hd
          have he : Earlier (S.nest σ a) c c' := ⟨pre, l, hl, hc'⟩
          have hc'i : c' ∈ S.ids := by
            have : c' ∈ S.nest σ a := by rw [hl]; simp [hc']
            exact (mem_nest.1 this).2
          exact h3 a ha _ c c' he.of_filter hci hc'i u d (q1 u hu).1 (hfr c k1)
            (hfr u ((m1 u).2 (Or.inr hu))) hRu hRd
        · intro d
          simp only [List.foldl_cons]
          rw [m2, m1, List.mem_append, or_assoc]
        · intro d hd c' hc'
          simp only [List.foldl_cons]
          rcases List.mem_append.1 hd with hd | hd
          · exact (m2 _).2 (Or.inl (n1 d hd c' hc'))
          · exact n2 d hd c' hc'
        · intro x hx
          simp only [List.foldl_cons]
          rcases List.mem_cons.1 hx with hx | hx
          · rw [hx]; exact (m2 _).2 (Or.inl k1)
          · exact k2 x hx
    obtain ⟨⟨N, e, q, s, m, n⟩, k⟩ := fold (S.nest σ a) [] (a :: p.1, p.2) (by simp) (by simp)
    have hin : a ∈ ((S.nest σ a).foldl (walk (S.nest σ) f) (a :: p.1, p.2)).1 :=
      (m a).2 (Or.inl (List.mem_cons_self ..))
    refine ⟨⟨N ++ [a], ?_, ?_, ?_, ?_, ?_⟩, hin⟩
    · simp only; rw [e, List.append_assoc]
    · intro d hd'
      rcases List.mem_append.1 hd' with hd' | hd'
      · obtain ⟨c, hc, hle, hfr⟩ := q d hd'
        have hc' := mem_nest.1 hc
        refine ⟨Below.deeper hc'.1 hc'.2 hle, fun x hx => ?_⟩
        refine Under.deeper (s := σ a) ?_ hc'.1 hc'.2 (hfr x (List.mem_cons_of_mem _ hx))
        intro hax; exact hd (hax ▸ hx)
      · rw [List.mem_singleton.1 hd']
        exact ⟨Below.self, fun x hx => Under.self (fun hax => hd (hax ▸ hx))⟩
    · refine List.pairwise_append.2 ⟨s, by simp, ?_⟩
      intro u hu d hd' _ _
      rw [List.mem_singleton.1 hd']
      obtain ⟨c, hc, hle, _⟩ := q u hu
      have hc' := mem_nest.1 hc
      exact Nat.lt_of_lt_of_le (h1 a ha _ c hc'.1 hc'.2) (hle.le h1 hc'.2)
    · intro d
      show d ∈ ((S.nest σ a).foldl (walk (S.nest σ) f) (a :: p.1, p.2)).1 ↔ _
      rw [m]; simp only [List.mem_cons, List.mem_append]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inr (Or.inr (by simp [h]))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · simp at h; exact Or.inl (Or.inl h)
    · intro d hd' c hc
      rcases List.mem_append.1 hd' with hd' | hd'
      · exact n d hd' c hc
      · rw [List.mem_singleton.1 hd'] at hc; exact k c hc

/-- Two strictly sorted lists with the same members are equal. -/
theorem sorted_ext (r : Nat → Nat) : ∀ (l1 l2 : List Nat),
    l1.Pairwise (fun a b => r b < r a) → l2.Pairwise (fun a b => r b < r a) →
    (∀ a, a ∈ l1 ↔ a ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: l2, _, _, h => absurd ((h b).2 (List.mem_cons_self ..)) (by simp)
  | a :: l1, [], _, _, h => absurd ((h a).1 (List.mem_cons_self ..)) (by simp)
  | a :: l1, b :: l2, h1, h2, h => by
    have p1 := List.pairwise_cons.1 h1
    have p2 := List.pairwise_cons.1 h2
    have hab : a = b := by
      rcases List.mem_cons.1 ((h a).1 (List.mem_cons_self ..)) with h' | h'
      · exact h'
      · rcases List.mem_cons.1 ((h b).2 (List.mem_cons_self ..)) with h'' | h''
        · exact h''.symm
        · have := p2.1 a h'; have := p1.1 b h''; omega
    subst hab
    congr 1
    refine sorted_ext r l1 l2 p1.2 p2.2 (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · rcases List.mem_cons.1 ((h c).1 (List.mem_cons_of_mem _ hc)) with h' | h'
      · have := p1.1 c hc; rw [h'] at this; omega
      · exact h'
    · rcases List.mem_cons.1 ((h c).2 (List.mem_cons_of_mem _ hc)) with h' | h'
      · have := p2.1 c hc; rw [h'] at this; omega
      · exact h'

/-- A list without repetitions is not longer than a list that contains it. -/
theorem length_le_of_nodup {α : Type} : ∀ (l1 l2 : List α), l1.Nodup →
    (∀ a ∈ l1, a ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l1, l2, h, hs => by
    obtain ⟨k1, k2, hk⟩ := List.append_of_mem (hs a (List.mem_cons_self ..))
    have h' := List.nodup_cons.1 h
    have := length_le_of_nodup l1 (k1 ++ k2) h'.2 (fun b hb => by
      have hb' := hs b (List.mem_cons_of_mem _ hb)
      rw [hk] at hb'
      have hba : b ≠ a := fun e => h'.1 (e ▸ hb)
      simpa [hba] using hb')
    rw [hk]; simp only [List.length_append, List.length_cons] at this ⊢; omega

theorem Active.mem_ids {S : Sys Ev Env Out} {σ : Config} (hr : S.root ∈ S.ids) {a : Nat}
    (h : Active S σ a) : a ∈ S.ids := by
  cases h with
  | root => exact hr
  | nested _ hc => exact (mem_nest.1 hc).2

/-- A list without repetitions is sorted by the positions in it. -/
theorem pairwise_idxOf (l : List Nat) (h : l.Nodup) :
    l.Pairwise (fun a b => l.idxOf a < l.idxOf b) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h' := List.nodup_cons.1 h
    have hs : ∀ x ∈ l, (a :: l).idxOf x = l.idxOf x + 1 := by
      intro x hx
      have : a ≠ x := fun e => h'.1 (e ▸ hx)
      have hb : (a == x) = false := beq_eq_false_iff_ne.2 this
      rw [List.idxOf_cons, hb]; rfl
    refine List.pairwise_cons.2 ⟨fun b hb => ?_, ?_⟩
    · rw [hs b hb, List.idxOf_cons_self]; omega
    · refine List.Pairwise.imp_of_mem (fun {x y} hx hy hxy => ?_) (ih h'.2)
      rw [hs x hx, hs y hy]; omega

/-- The visiting order is sorted against the multiplication order (for the automata
of `R`) and holds exactly the active automata. -/
theorem visitOrder_spec (S : Sys Ev Env Out) (ord : List Nat) (hord : IsOrder S ord)
    (hroot : S.root ∈ S.ids) (R : Nat → Prop) (h1 : Req1 S ord) (h3 : Req3On S ord R)
    (depth : Nat) (hdepth : ord.length ≤ depth) (σ : Config) :
    (S.visitOrder depth σ).Pairwise (fun a b => R a → R b → ord.idxOf b < ord.idxOf a) ∧
    ∀ a, a ∈ S.visitOrder depth σ ↔ Active S σ a := by
  have hlen : ∀ a ∈ S.ids, ord.idxOf a < ord.length :=
    fun a ha => List.idxOf_lt_length_of_mem ((hord.2 a).2 ha)
  obtain ⟨⟨N, e, _, s, m, n⟩, k⟩ :=
    walk_ok S σ ord R h1 h3 hlen depth S.root ([], []) hroot (by omega)
  have e' : S.visitOrder depth σ = N := by simpa [Sys.visitOrder] using e
  rw [e']
  refine ⟨s, fun a => ⟨?_, ?_⟩⟩
  · -- only active automata get into the walk
    intro ha
    have : ∀ (f : Nat) (a : Nat) (p : List Nat × List Nat), Active S σ a →
        (∀ d ∈ p.2, Active S σ d) → ∀ d ∈ (walk (S.nest σ) f p a).2, Active S σ d := by
      intro f
      induction f with
      | zero => intro a p _ hp; exact hp
      | succ f ih =>
        intro a p ha hp
        by_cases hd : a ∈ p.1
        · simp only [walk, hd, if_true]; exact hp
        · simp only [walk, hd, if_false]
          have fold : ∀ (l : List Nat) (q : List Nat × List Nat), (∀ c ∈ l, c ∈ S.nest σ a) →
              (∀ d ∈ q.2, Active S σ d) → ∀ d ∈ (l.foldl (walk (S.nest σ) f) q).2, Active S σ d := by
            intro l
            induction l with
            | nil => intro q _ hq; exact hq
            | cons c l ihl =>
              intro q hl hq
              exact ihl _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
                (ih c q (Active.nested ha (hl c (List.mem_cons_self ..))) hq)
          intro d hd'
          rcases List.mem_append.1 hd' with hd' | hd'
          · exact fold (S.nest σ a) (a :: p.1, p.2) (fun _ h => h) hp d hd'
          · rw [List.mem_singleton.1 hd']; exact ha
    exact this depth S.root ([], []) Active.root (by simp) a (by
      have : (walk (S.nest σ) depth ([], []) S.root).2 = N := by simpa using e
      rw [this]; exact ha)
  · intro ha
    induction ha with
    | root => simpa using (m S.root).1 k
    | nested _ hc ih => simpa using (m _).1 (n _ ih _ hc)

open Classical in
/-- Requirement 1 and requirement 3 for the set `R` imply: in every state the system visits the
active automata OF `R` in the multiplication order read backwards. -/
theorem visitOrder_eq_on (S : Sys Ev Env Out) (ord : List Nat) (hord : IsOrder S ord)
    (hroot : S.root ∈ S.ids) (R : Nat → Prop) (h1 : Req1 S ord) (h3 : Req3On S ord R)
    (depth : Nat) (hdepth : ord.length ≤ depth) (σ : Config) :
    (S.visitOrder depth σ).filter (fun a => decide (R a)) =
      (ord.reverse.filter (fun a => decide (Active S σ a))).filter (fun a => decide (R a)) := by
  have h := visitOrder_spec S ord hord hroot R h1 h3 depth hdepth σ
  refine sorted_ext ord.idxOf _ _ ?_ ?_ (fun a => ?_)
  · refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) (h.1.filter _)
    exact hab (by simpa using (List.mem_filter.1 ha).2) (by simpa using (List.mem_filter.1 hb).2)
  · exact ((List.pairwise_reverse.2 (pairwise_idxOf ord hord.1)).filter _).filter _
  · simp only [List.mem_filter, List.mem_reverse, decide_eq_true_eq]
    rw [h.2]
    exact ⟨fun ha => ⟨⟨(hord.2 a).2 (ha.1.mem_ids hroot), ha.1⟩, ha.2⟩, fun ha => ⟨ha.1.2, ha.2⟩⟩

open Classical in
/-- Requirements 1 and 3 imply: in every state the system visits the active automata
in the multiplication order read backwards. -/
theorem visitOrder_eq (S : Sys Ev Env Out) (ord : List Nat) (hord : IsOrder S ord)
    (hroot : S.root ∈ S.ids) (h1 : Req1 S ord) (h3 : Req3 S ord)
    (depth : Nat) (hdepth : ord.length ≤ depth) (σ : Config) :
    S.visitOrder depth σ = ord.reverse.filter (fun a => decide (Active S σ a)) := by
  have h := visitOrder_eq_on S ord hord hroot (fun _ => True) h1 (h3.on h1 _) depth hdepth σ
  rw [List.filter_eq_self.2 (by simp), List.filter_eq_self.2 (by simp)] at h
  exact h

/-- Automata that cannot react on the event may be left out of the list. -/
theorem fireAll_filter (S : Sys Ev Env Out) (i : Input Ev Env) (p : Nat → Bool)
    (hp : ∀ a, p a = false → ∀ s, (S.aut a).trans s i.event = []) (l : List Nat)
    (r : Config × List Out) : S.fireAll i (l.filter p) r = S.fireAll i l r := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    cases hpa : p a with
    | true =>
      rw [List.filter_cons_of_pos hpa]
      exact ih _
    | false =>
      rw [List.filter_cons_of_neg (by simp [hpa]), ih]
      have h : (S.aut a).react i (r.1 a) r.1 = (r.1 a, []) := by
        simp [Automaton.react, Automaton.find, hp a hpa]
      have hu : upd r.1 a (r.1 a) = r.1 := by
        funext b; unfold upd; split
        · next hb => rw [hb]
        · rfl
      show _ = S.fireAll i l (upd r.1 a ((S.aut a).react i (r.1 a) r.1).1,
        r.2 ++ ((S.aut a).react i (r.1 a) r.1).2)
      rw [h, hu]; simp

end Fsm
