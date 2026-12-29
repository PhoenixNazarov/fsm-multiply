/-
Executable checks of the requirements. If a check returns `true`, the requirement holds
(this is proved here). The checks are used in `Examples.lean` to show that the
hypotheses of the theorems hold for real systems.
-/
import FsmProduct.Main

namespace Fsm

variable {Ev Env Out : Type}

/-- All automata nested in some state of `a`. -/
def Sys.kids (S : Sys Ev Env Out) (a : Nat) : List Nat :=
  ((S.aut a).states.flatten).filter (fun c => decide (c ∈ S.ids))

theorem mem_states_of_nested {m : Automaton Ev Env Out} {s c : Nat} (h : c ∈ m.nested s) :
    m.nested s ∈ m.states := by
  unfold Automaton.nested at h ⊢
  rw [List.getD_eq_getElem?_getD] at h ⊢
  cases hs : m.states[s]? with
  | none => rw [hs] at h; simp at h
  | some l => simpa using List.mem_of_getElem? hs

theorem mem_kids {S : Sys Ev Env Out} {a s c : Nat} (h : c ∈ (S.aut a).nested s) (hc : c ∈ S.ids) :
    c ∈ S.kids a := by
  simp only [Sys.kids, List.mem_filter, List.mem_flatten, decide_eq_true_eq]
  exact ⟨⟨_, mem_states_of_nested h, h⟩, hc⟩

def IsOrder.check (S : Sys Ev Env Out) (ord : List Nat) : Bool :=
  decide ord.Nodup && ord.all (fun a => decide (a ∈ S.ids)) && S.ids.all (fun a => decide (a ∈ ord))

theorem isOrder_of_check {S : Sys Ev Env Out} {ord : List Nat} (h : IsOrder.check S ord = true) :
    IsOrder S ord := by
  simp only [IsOrder.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, fun a => ⟨h.1.2 a, h.2 a⟩⟩

def Req1.check (S : Sys Ev Env Out) (ord : List Nat) : Bool :=
  S.ids.all (fun p => (S.kids p).all (fun c => decide (ord.idxOf p < ord.idxOf c)))

theorem req1_of_check {S : Sys Ev Env Out} {ord : List Nat} (h : Req1.check S ord = true) :
    Req1 S ord := by
  simp only [Req1.check, decide_eq_true_eq, List.all_eq_true] at h
  exact fun p hp s c hc hi => h p hp c (mem_kids hc hi)

/-- Collects what is nested in the automata of `l`, never entering `x`. -/
def Sys.collect (S : Sys Ev Env Out) (x : Option Nat) : Nat → List Nat → List Nat
  | 0,     l => l
  | f + 1, l => S.collect x f
      (l ++ (l.flatMap S.kids).filter (fun c => decide (some c ≠ x) && decide (c ∉ l)))

/-- `l` has everything nested in its members, except `x`. -/
def Sys.full (S : Sys Ev Env Out) (x : Option Nat) (l : List Nat) : Bool :=
  l.all (fun a => (S.kids a).all (fun c => decide (some c = x) || decide (c ∈ l)))

theorem Under.start_ne {S : Sys Ev Env Out} {x y d : Nat} (h : Under S x y d) : y ≠ x := by
  cases h <;> assumption

theorem under_mem {S : Sys Ev Env Out} {x : Nat} {l : List Nat} (hl : S.full (some x) l = true)
    {y d : Nat} (h : Under S x y d) (hy : y ∈ l) : d ∈ l := by
  simp only [Sys.full, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Option.some.injEq] at hl
  induction h with
  | self => exact hy
  | deeper _ hc hi hu ih =>
    exact ih ((hl _ hy _ (mem_kids hc hi)).resolve_left hu.start_ne)

theorem below_mem {S : Sys Ev Env Out} {l : List Nat} (hl : S.full none l = true)
    {y d : Nat} (h : Below S y d) (hy : y ∈ l) : d ∈ l := by
  simp only [Sys.full, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  induction h with
  | self => exact hy
  | deeper hc hi _ ih => exact ih ((hl _ hy _ (mem_kids hc hi)).resolve_left (by simp))

/-- All pairs (earlier, later) of a list. -/
def pairs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: l => l.map (fun y => (x, y)) ++ pairs l

theorem mem_pairs {l : List Nat} {x y : Nat} (h : Earlier l x y) : (x, y) ∈ pairs l := by
  induction l with
  | nil => obtain ⟨l1, l2, h, _⟩ := h; simp at h
  | cons a l ih =>
    obtain ⟨l1, l2, h, hy⟩ := h
    simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq]
    cases l1 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact Or.inl ⟨y, h.2 ▸ hy, h.1, rfl⟩
    | cons b l1 =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact Or.inr (ih ⟨l1, l2, h.2, hy⟩)

/-- Check of requirement 3 for the automata with `r a = true`. -/
def Req3On.check (S : Sys Ev Env Out) (ord : List Nat) (r : Nat → Bool) : Bool :=
  let n := S.ids.length
  S.ids.all fun p => (S.aut p).states.all fun l => (pairs l).all fun xy =>
    let us := S.collect none n [xy.1]
    let ds := S.collect (some xy.1) n [xy.2]
    decide (xy.1 ∉ S.ids) || decide (xy.2 ∉ S.ids) ||
      (S.full none us && decide (xy.1 ∈ us) && S.full (some xy.1) ds && decide (xy.2 ∈ ds) &&
        us.all fun u =>
          let du := S.collect (some u) n [xy.2]
          S.full (some u) du && decide (xy.2 ∈ du) &&
            ds.all fun d => !r u || !r d || decide (d ∉ du) || decide (d = u) ||
              decide (ord.idxOf d < ord.idxOf u))

theorem Under.end_ne {S : Sys Ev Env Out} {x y d : Nat} (h : Under S x y d) : d ≠ x := by
  induction h <;> assumption

theorem req3On_of_check {S : Sys Ev Env Out} {ord : List Nat} {r : Nat → Bool} {R : Nat → Prop}
    (hR : ∀ a, R a → r a = true) (h : Req3On.check S ord r = true) : Req3On S ord R := by
  intro p hp s x y he hx hy u d hu hd hdu hRu hRd
  have hl : (S.aut p).nested s ∈ (S.aut p).states := by
    obtain ⟨l1, l2, e, _⟩ := he
    exact mem_states_of_nested (c := x) (by rw [e]; simp)
  simp only [Req3On.check, List.all_eq_true] at h
  have h' := h p hp _ hl _ (mem_pairs he)
  simp only [hx, hy, not_true, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h'
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h'
  obtain ⟨⟨h6, h7⟩, h8⟩ := h5 u (below_mem h1 hu h2)
  have h9 := h8 d (under_mem h3 hd h4)
  simpa [hR u hRu, hR d hRd, under_mem h6 hdu h7, hdu.end_ne] using h9

/-- Requirement 3 in the simple form follows from the check with all automata. -/
theorem req3_of_check {S : Sys Ev Env Out} {ord : List Nat}
    (h : Req3On.check S ord (fun _ => true) = true) : Req3 S ord :=
  fun p hp s x y he hx hy d hd =>
    req3On_of_check (R := fun _ => True) (fun _ _ => rfl) h p hp s x y he hx hy x d
      Below.self hd hd trivial trivial

end Fsm
