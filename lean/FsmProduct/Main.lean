/-
Main theorems of stage 1: nested automata, guards on the environment and on the states of
other automata, priorities, outputs. No addressed events (they are in `AddrBasic.lean`).

* `product_step`      : one step of the product = the active automata react one after another in
                        the multiplication order read backwards. Needs only requirement 1.
* `core_step`         : if the system visits the active automata in the same order in every
                        state, then one product step = one system step.
* `product_equiv`     : requirements 1 and 3 imply that the product and the system give the same
                        states and outputs on EVERY finite word, from every state.
* `product_equiv_ev`  : the same when requirement 3 is asked only for pairs of automata which react
                        on a common event (`product_equiv` follows from it).
* `product_equiv_start` : the same from the start states.
* `view_injective`    : different states of the product are different combinations of
                        states of the automata, so nothing extra is hidden in them.
-/
import FsmProduct.Order

namespace Fsm

variable {Ev Env Out : Type}

/-! ### Small facts -/

theorem fireAll_cons (S : Sys Ev Env Out) (i) (a : Nat) (l : List Nat) (σ : Config) (o : List Out) :
    S.fireAll i (a :: l) (σ, o) = S.fireAll i l
      (upd σ a ((S.aut a).react i (σ a) σ).1, o ++ ((S.aut a).react i (σ a) σ).2) := rfl

theorem fireAll_acc (S : Sys Ev Env Out) (i) (l : List Nat) (σ : Config) (o : List Out) :
    S.fireAll i l (σ, o) = ((S.fireAll i l (σ, [])).1, o ++ (S.fireAll i l (σ, [])).2) := by
  induction l generalizing σ o with
  | nil => simp [Sys.fireAll]
  | cons a l ih =>
    rw [fireAll_cons, fireAll_cons, ih,
      ih (upd σ a ((S.aut a).react i (σ a) σ).1) ([] ++ ((S.aut a).react i (σ a) σ).2)]
    simp [List.append_assoc]

/-- The part `l` contains all parents of its members. -/
def Closed (S : Sys Ev Env Out) (l : List Nat) : Prop :=
  ∀ p ∈ S.ids, ∀ s, ∀ c ∈ (S.aut p).nested s, c ∈ S.ids → c ∈ l → p ∈ l

/-- Whether an automaton of `l` is active depends only on the states of the automata of `l`. -/
theorem active_congr {S : Sys Ev Env Out} (hroot : S.root ∈ S.ids) {l : List Nat} (hl : Closed S l)
    {σ τ : Config} (h : ∀ a ∈ l, σ a = τ a) {z : Nat} (hz : z ∈ l) (ha : Active S σ z) :
    Active S τ z := by
  induction ha with
  | root => exact Active.root
  | @nested p c hp hc ih =>
    have hc' := mem_nest.1 hc
    have hpl := hl p (hp.mem_ids hroot) _ _ hc'.1 hc'.2 hz
    exact Active.nested (ih hpl) (mem_nest.2 ⟨h p hpl ▸ hc'.1, hc'.2⟩)

open Classical in
/-- What is known about the product `P` of the automata of `l` (in the order of multiplication). -/
structure Good (S : Sys Ev Env Out) (l : List Nat) (P : Open Ev Env Out) : Prop where
  ids   : P.ids = l
  other : ∀ s ext b, b ∉ l → P.view s ext b = ext b
  own   : ∀ s ext ext' b, b ∈ l → P.view s ext b = P.view s ext' b
  nested : ∀ s ext y, y ∉ l →
    (y ∈ P.nested s ↔ ∃ z ∈ l, Active S (P.view s ext) z ∧ y ∈ (S.aut z).nested (P.view s ext z))
  step  : ∀ ext s i, (P.view (P.step ext s i).1 ext, (P.step ext s i).2) =
    S.fireAll i (l.reverse.filter (fun a => decide (Active S (P.view s ext) a))) (P.view s ext, [])

open Classical in
theorem good_single (S : Sys Ev Env Out) : Good S [S.root] (Open.single S.root (S.aut S.root)) where
  ids := rfl
  other := fun s ext b hb => upd_other _ _ (by simpa using hb)
  own := fun s ext ext' b hb => by
    rw [List.mem_singleton.1 hb]; simp [Open.single, upd_same]
  nested := fun s ext y hy => by
    have hy' : y ≠ S.root := by simpa using hy
    simp only [Open.single, List.mem_filter, List.mem_singleton, exists_eq_left, upd_same]
    exact ⟨fun h => ⟨Active.root, h.1⟩, fun h => ⟨h.2, by simp [hy']⟩⟩
  step := fun ext s i => by
    have : Active S (upd ext S.root s) S.root := Active.root
    have hf : [S.root].reverse.filter (fun a => decide (Active S (upd ext S.root s) a)) = [S.root] := by
      simp [this]
    show (upd ext S.root ((S.aut S.root).react i s (upd ext S.root s)).1,
      ((S.aut S.root).react i s (upd ext S.root s)).2) = S.fireAll i
        ([S.root].reverse.filter (fun a => decide (Active S (upd ext S.root s) a))) (upd ext S.root s, [])
    rw [hf, fireAll_cons, upd_same]
    show _ = (_, _)
    simp only [List.nil_append]
    congr 1
    funext b
    simp only [upd]; split <;> rfl

open Classical in
/-- One multiplication keeps the facts. -/
theorem good_mul {S : Sys Ev Env Out} {l : List Nat} {P : Open Ev Env Out} (hP : Good S l P)
    (hroot : S.root ∈ S.ids) (hrl : S.root ∈ l) {x : Nat} (hx : x ∉ l) (hxi : x ∈ S.ids)
    (hl : Closed S l)
    (hxp : ∀ p ∈ S.ids, ∀ s, x ∈ (S.aut p).nested s → p ∈ l) :
    Good S (l ++ [x]) (P.mul x (S.aut x)) := by
  -- `x` is in the nested list of `P` exactly when it is active in the system
  have hact : ∀ (p : P.State) (ext : Config),
      x ∈ P.nested p ↔ Active S (P.view p ext) x := by
    intro p ext
    rw [hP.nested p ext x hx]
    constructor
    · rintro ⟨z, _, ha, hn⟩; exact Active.nested ha (mem_nest.2 ⟨hn, hxi⟩)
    · intro ha
      cases ha with
      | root => exact absurd hrl hx
      | @nested p' _ hp hc =>
        exact ⟨p', hxp p' (hp.mem_ids hroot) _ (mem_nest.1 hc).1, hp, (mem_nest.1 hc).1⟩
  have hxv : ∀ (p : P.State) (ext : Config) (q : Nat), P.view p (upd ext x q) x = q :=
    fun p ext q => by rw [hP.other _ _ _ hx, upd_same]
  have hupd : ∀ (p : P.State) (ext : Config) (q q' : Nat),
      P.view p (upd ext x q') = upd (P.view p (upd ext x q)) x q' := by
    intro p ext q q'
    funext b
    by_cases hbx : b = x
    · rw [hbx, upd_same, hxv]
    · rw [upd_other _ _ hbx]
      by_cases hb : b ∈ l
      · exact hP.own _ _ _ _ hb
      · rw [hP.other _ _ _ hb, hP.other _ _ _ hb, upd_other _ _ hbx, upd_other _ _ hbx]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Open.mul, hP.ids]
  · intro s ext b hb
    simp only [List.mem_append, List.mem_singleton, not_or] at hb
    show P.view s.1 (upd ext x s.2) b = ext b
    rw [hP.other _ _ _ hb.1, upd_other _ _ hb.2]
  · intro s ext ext' b hb
    show P.view s.1 (upd ext x s.2) b = P.view s.1 (upd ext' x s.2) b
    rcases List.mem_append.1 hb with hb | hb
    · exact hP.own _ _ _ _ hb
    · rw [List.mem_singleton.1 hb, hxv, hxv]
  · intro s ext y hy
    have hy' := hy
    simp only [List.mem_append, List.mem_singleton, not_or] at hy'
    show y ∈ (if x ∈ P.nested s.1 then _ else _) ↔ ∃ z ∈ l ++ [x],
      Active S (P.view s.1 (upd ext x s.2)) z ∧ y ∈ (S.aut z).nested (P.view s.1 (upd ext x s.2) z)
    have hold := hP.nested s.1 (upd ext x s.2) y hy'.1
    by_cases hc : x ∈ P.nested s.1
    · simp only [hc, if_true, List.mem_filter, List.mem_append, hP.ids, decide_eq_true_eq, hold]
      constructor
      · rintro ⟨⟨z, hz, h⟩ | h, _⟩
        · exact ⟨z, Or.inl hz, h⟩
        · exact ⟨x, by simp, (hact _ _).1 hc, by rw [hxv]; exact h⟩
      · rintro ⟨z, hz | hz, h⟩
        · exact ⟨Or.inl ⟨z, hz, h⟩, by simpa using hy'⟩
        · rw [List.mem_singleton.1 hz, hxv] at h
          exact ⟨Or.inr h.2, by simpa using hy'⟩
    · simp only [hc, if_false, hold]
      constructor
      · rintro ⟨z, hz, h⟩; exact ⟨z, by simp [hz], h⟩
      · rintro ⟨z, hz, h⟩
        rcases List.mem_append.1 hz with hz | hz
        · exact ⟨z, hz, h⟩
        · rw [List.mem_singleton.1 hz] at h
          exact absurd ((hact _ _).2 h.1) hc
  · intro ext s i
    show (let r1 := if x ∈ P.nested s.1 then (S.aut x).react i s.2 (P.view s.1 (upd ext x s.2))
            else (s.2, [])
          (P.view (P.step (upd ext x r1.1) s.1 i).1 (upd ext x r1.1),
            r1.2 ++ (P.step (upd ext x r1.1) s.1 i).2)) =
      S.fireAll i ((l ++ [x]).reverse.filter (fun a => decide (Active S (P.view s.1 (upd ext x s.2)) a)))
        (P.view s.1 (upd ext x s.2), [])
    rw [show (l ++ [x]).reverse = x :: l.reverse by simp, List.filter_cons]
    by_cases hc : x ∈ P.nested s.1
    · have ha := (hact s.1 (upd ext x s.2)).1 hc
      simp only [hc, if_true, ha, decide_true]
      generalize hr : (S.aut x).react i s.2 (P.view s.1 (upd ext x s.2)) = r
      have hs := hP.step (upd ext x r.1) s.1 i
      have hv := hupd s.1 ext s.2 r.1
      have hf : l.reverse.filter (fun a => decide (Active S (P.view s.1 (upd ext x r.1)) a)) =
          l.reverse.filter (fun a => decide (Active S (P.view s.1 (upd ext x s.2)) a)) := by
        refine List.filter_congr (fun a ha => ?_)
        have hal := List.mem_reverse.1 ha
        rw [decide_eq_decide]
        exact ⟨active_congr hroot hl (fun b hb => hP.own _ _ _ _ hb) hal,
          active_congr hroot hl (fun b hb => hP.own _ _ _ _ hb) hal⟩
      rw [hf, hv] at hs
      have h1 := congrArg Prod.fst hs
      have h2 := congrArg Prod.snd hs
      simp only at h1 h2
      rw [fireAll_cons, hxv, hr, fireAll_acc, h1, h2, List.nil_append]
    · have ha : ¬ Active S (P.view s.1 (upd ext x s.2)) x := fun h => hc ((hact _ _).2 h)
      simp only [hc, if_false, ha, decide_false, List.nil_append, Bool.false_eq_true]
      exact hP.step (upd ext x s.2) s.1 i

/-- The chain of products has the facts for all automata of the order. -/
theorem good_product (S : Sys Ev Env Out) (rest : List Nat)
    (hord : IsOrder S (S.root :: rest)) (h1 : Req1 S (S.root :: rest)) :
    Good S (S.root :: rest) (S.product S.root rest) := by
  have hroot : S.root ∈ S.ids := (hord.2 _).1 (List.mem_cons_self ..)
  have key : ∀ (todo l : List Nat) (P : Open Ev Env Out), Good S l P → S.root ∈ l →
      S.root :: rest = l ++ todo →
      Good S (S.root :: rest) (todo.foldl (fun P x => P.mul x (S.aut x)) P) := by
    intro todo
    induction todo with
    | nil => intro l P hP _ he; rw [he, List.append_nil]; exact hP
    | cons x todo ih =>
      intro l P hP hrl he
      have hnd : (l ++ x :: todo).Nodup := he ▸ hord.1
      have hxl : x ∉ l := fun h =>
        (List.pairwise_append.1 hnd).2.2 x h x (List.mem_cons_self ..) rfl
      have hxi : x ∈ S.ids := (hord.2 x).1 (by rw [he]; simp)
      -- everything that stands before a member of `l` (or before `x`) is in `l`
      have pre : ∀ p c, Before (S.root :: rest) p c → (c ∈ l ∨ c = x) → p ∈ l := by
        intro p c hb hc
        apply Classical.byContradiction
        intro hp
        unfold Before at hb
        rw [he, List.idxOf_append, List.idxOf_append, if_neg hp] at hb
        rcases hc with hc | hc
        · rw [if_pos hc] at hb
          have := List.idxOf_lt_length_of_mem hc
          omega
        · rw [hc, if_neg hxl, List.idxOf_cons_self] at hb
          omega
      refine ih (l ++ [x]) (P.mul x (S.aut x))
        (good_mul hP hroot hrl hxl hxi ?_ ?_) (by simp [hrl]) (by simp [he])
      · exact fun p hp s c hc hci hcl => pre p c (h1 p hp s c hc hci) (Or.inl hcl)
      · exact fun p hp s hc => pre p x (h1 p hp s x hc hxi) (Or.inr rfl)
  exact key rest [S.root] _ (good_single S) (by simp) rfl

/-! ### Theorems -/

open Classical in
/-- One step of the product: the active automata react one after another in the
multiplication order read backwards. Only requirement 1 is needed. -/
theorem product_step (S : Sys Ev Env Out) (rest : List Nat)
    (hord : IsOrder S (S.root :: rest)) (h1 : Req1 S (S.root :: rest))
    (ext : Config) (s : (S.product S.root rest).State) (i : Input Ev Env) :
    let P := S.product S.root rest
    (P.view (P.step ext s i).1 ext, (P.step ext s i).2) =
      S.fireAll i ((S.root :: rest).reverse.filter (fun a => decide (Active S (P.view s ext) a)))
        (P.view s ext, []) :=
  (good_product S rest hord h1).step ext s i

open Classical in
/-- Core lemma. If in every state the system visits the active automata in the multiplication
order read backwards, then one step of the product = one step of the system. -/
theorem core_step (S : Sys Ev Env Out) (rest : List Nat)
    (hord : IsOrder S (S.root :: rest)) (h1 : Req1 S (S.root :: rest)) (depth : Nat)
    (hvisit : ∀ σ, S.visitOrder depth σ =
      (S.root :: rest).reverse.filter (fun a => decide (Active S σ a)))
    (ext : Config) (s : (S.product S.root rest).State) (i : Input Ev Env) :
    let P := S.product S.root rest
    (P.view (P.step ext s i).1 ext, (P.step ext s i).2) = S.step depth i (P.view s ext) := by
  intro P
  rw [S.visit_order, hvisit]
  exact product_step S rest hord h1 ext s i

/-- From equal steps to equal work on every finite word. -/
theorem run_eq_of_step (S : Sys Ev Env Out) (P : Open Ev Env Out) (ext : Config) (depth : Nat)
    (h : ∀ s i, (P.view (P.step ext s i).1 ext, (P.step ext s i).2) = S.step depth i (P.view s ext))
    (w : List (Input Ev Env)) (s : P.State) :
    (P.run ext w s).map (fun r => (P.view r.1 ext, r.2)) = S.run depth w (P.view s ext) := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih =>
    simp only [Open.run, Sys.run, List.map_cons]
    rw [ih, ← h s i]

/-- One step under requirement 1 and requirement 3 by events. -/
theorem step_ev (S : Sys Ev Env Out) (rest : List Nat)
    (hord : IsOrder S (S.root :: rest))
    (h1 : Req1 S (S.root :: rest)) (h3 : Req3Ev S (S.root :: rest))
    (depth : Nat) (hdepth : S.ids.length ≤ depth)
    (ext : Config) (s : (S.product S.root rest).State) (i : Input Ev Env) :
    let P := S.product S.root rest
    (P.view (P.step ext s i).1 ext, (P.step ext s i).2) = S.step depth i (P.view s ext) := by
  classical
  have hroot : S.root ∈ S.ids := (hord.2 _).1 (List.mem_cons_self ..)
  have hlen : (S.root :: rest).length ≤ S.ids.length :=
    length_le_of_nodup _ _ hord.1 (fun a ha => (hord.2 a).1 ha)
  intro P
  have hno : ∀ a, decide ((S.aut a).ReactsOn i.event) = false →
      ∀ s, (S.aut a).trans s i.event = [] := by
    intro a ha s
    have ha' : ¬ (S.aut a).ReactsOn i.event := by simpa using ha
    apply Classical.byContradiction
    intro hne; exact ha' ⟨s, hne⟩
  rw [S.visit_order, ← fireAll_filter S i _ hno,
    visitOrder_eq_on S _ hord hroot _ h1 (h3 i.event) depth (Nat.le_trans hlen hdepth),
    fireAll_filter S i _ hno]
  exact product_step S rest hord h1 ext s i

/-- MAIN THEOREM of stage 1, general form: requirement 3 is asked only for pairs of automata
that react on a common event. -/
theorem product_equiv_ev (S : Sys Ev Env Out) (rest : List Nat)
    (hord : IsOrder S (S.root :: rest))
    (h1 : Req1 S (S.root :: rest)) (h3 : Req3Ev S (S.root :: rest))
    (depth : Nat) (hdepth : S.ids.length ≤ depth)
    (ext : Config) (w : List (Input Ev Env)) (s : (S.product S.root rest).State) :
    let P := S.product S.root rest
    (P.run ext w s).map (fun r => (P.view r.1 ext, r.2)) = S.run depth w (P.view s ext) :=
  run_eq_of_step S _ ext depth (step_ev S rest hord h1 h3 depth hdepth ext) w s

/-- MAIN THEOREM of stage 1. If the multiplication order starts with the root, lists every
automaton once and satisfies requirements 1 and 3, then for every initial state `s` of the
product and for every finite word `w` the product and the system give, step by step,
the same states of all automata and the same lists of outputs. -/
theorem product_equiv (S : Sys Ev Env Out) (rest : List Nat)
    (hord : IsOrder S (S.root :: rest))
    (h1 : Req1 S (S.root :: rest)) (h3 : Req3 S (S.root :: rest))
    (depth : Nat) (hdepth : S.ids.length ≤ depth)
    (ext : Config) (w : List (Input Ev Env)) (s : (S.product S.root rest).State) :
    let P := S.product S.root rest
    (P.run ext w s).map (fun r => (P.view r.1 ext, r.2)) = S.run depth w (P.view s ext) :=
  product_equiv_ev S rest hord h1 (fun _ => h3.on h1 _) depth hdepth ext w s

/-- The start state of the product is the combination of the start states. -/
theorem product_start (S : Sys Ev Env Out) (rest : List Nat) (hnd : (S.root :: rest).Nodup)
    (ext : Config) (a : Nat) :
    (S.product S.root rest).view (S.product S.root rest).start ext a =
      if a ∈ S.root :: rest then (S.aut a).start else ext a := by
  have key : ∀ (todo l : List Nat) (P : Open Ev Env Out), (l ++ todo).Nodup →
      (∀ ext a, P.view P.start ext a = if a ∈ l then (S.aut a).start else ext a) →
      ∀ ext a, (todo.foldl (fun P x => P.mul x (S.aut x)) P).view
        (todo.foldl (fun P x => P.mul x (S.aut x)) P).start ext a =
          if a ∈ l ++ todo then (S.aut a).start else ext a := by
    intro todo
    induction todo with
    | nil => intro l P _ hP; simpa using hP
    | cons x todo ih =>
      intro l P hnd hP ext a
      have := ih (l ++ [x]) (P.mul x (S.aut x)) (by simpa using hnd) (by
        intro ext a
        show P.view P.start (upd ext x (S.aut x).start) a = _
        rw [hP]
        by_cases hal : a ∈ l
        · simp [hal]
        · by_cases hax : a = x
          · subst hax; simp [hal, upd_same]
          · simp [hal, hax, upd_other]) ext a
      simpa using this
  refine key rest [S.root] (Open.single S.root (S.aut S.root)) hnd ?_ ext a
  intro ext a
  by_cases ha : a = S.root
  · subst ha; simp [Open.single, upd]
  · simp [Open.single, upd, ha]

/-- The start states of all automata. -/
def Sys.startConfig (S : Sys Ev Env Out) : Config := fun a => (S.aut a).start

/-- The main theorem from the start states: the outputs and the states are the same
on every finite word. (`Req3` gives `Req3Ev` by `Req3.on`.) -/
theorem product_equiv_start (S : Sys Ev Env Out) (rest : List Nat)
    (hord : IsOrder S (S.root :: rest))
    (h1 : Req1 S (S.root :: rest)) (h3 : Req3Ev S (S.root :: rest))
    (depth : Nat) (hdepth : S.ids.length ≤ depth) (w : List (Input Ev Env)) :
    let P := S.product S.root rest
    (P.run S.startConfig w P.start).map (fun r => (P.view r.1 S.startConfig, r.2)) =
      S.run depth w S.startConfig := by
  intro P
  have h : P.view P.start S.startConfig = S.startConfig := by
    funext a; rw [product_start S rest hord.1]; split <;> rfl
  have := product_equiv_ev S rest hord h1 h3 depth hdepth S.startConfig w P.start
  simp only [P] at h this ⊢
  rw [this, h]

/-- Different states of the product are different combinations of states of the automata. -/
theorem view_injective (S : Sys Ev Env Out) (rest : List Nat) (hnd : (S.root :: rest).Nodup)
    (ext : Config) (s t : (S.product S.root rest).State)
    (h : ∀ a ∈ S.root :: rest, (S.product S.root rest).view s ext a =
      (S.product S.root rest).view t ext a) : s = t := by
  have key : ∀ (todo l : List Nat) (P : Open Ev Env Out), (l ++ todo).Nodup →
      (∀ s ext b, b ∉ l → P.view s ext b = ext b) →
      (∀ s ext ext' b, b ∈ l → P.view s ext b = P.view s ext' b) →
      (∀ ext s t, (∀ a ∈ l, P.view s ext a = P.view t ext a) → s = t) →
      ∀ ext s t, (∀ a ∈ l ++ todo,
        (todo.foldl (fun P x => P.mul x (S.aut x)) P).view s ext a =
        (todo.foldl (fun P x => P.mul x (S.aut x)) P).view t ext a) → s = t := by
    intro todo
    induction todo with
    | nil => intro l P _ _ _ hP ext s t h; exact hP ext s t (by simpa using h)
    | cons x todo ih =>
      intro l P hnd hoth hown hP ext s t h
      have hxl : x ∉ l := fun h =>
        (List.pairwise_append.1 hnd).2.2 x h x (List.mem_cons_self ..) rfl
      refine ih (l ++ [x]) (P.mul x (S.aut x)) (by simpa using hnd) ?_ ?_ ?_ ext s t (by simpa using h)
      · intro s ext b hb
        simp only [List.mem_append, List.mem_singleton, not_or] at hb
        show P.view s.1 (upd ext x s.2) b = ext b
        rw [hoth _ _ _ hb.1, upd_other _ _ hb.2]
      · intro s ext ext' b hb
        show P.view s.1 (upd ext x s.2) b = P.view s.1 (upd ext' x s.2) b
        rcases List.mem_append.1 hb with hb | hb
        · exact hown _ _ _ _ hb
        · rw [List.mem_singleton.1 hb, hoth _ _ _ hxl, hoth _ _ _ hxl, upd_same, upd_same]
      · intro ext s t h
        have h2 : s.2 = t.2 := by
          have := h x (by simp)
          change P.view s.1 (upd ext x s.2) x = P.view t.1 (upd ext x t.2) x at this
          rwa [hoth _ _ _ hxl, hoth _ _ _ hxl, upd_same, upd_same] at this
        have h1 : s.1 = t.1 := by
          refine hP (upd ext x s.2) s.1 t.1 (fun a ha => ?_)
          have := h a (by simp [ha])
          change P.view s.1 (upd ext x s.2) a = P.view t.1 (upd ext x t.2) a at this
          rwa [← h2] at this
        exact Prod.ext h1 h2
  refine key rest [S.root] (Open.single S.root (S.aut S.root)) hnd ?_ ?_ ?_ ext s t h
  · intro s ext b hb; exact upd_other _ _ (by simpa using hb)
  · intro s ext ext' b hb; rw [List.mem_singleton.1 hb]; simp [Open.single, upd_same]
  · intro ext s t h; simpa [Open.single, upd_same] using h S.root (by simp)

end Fsm
