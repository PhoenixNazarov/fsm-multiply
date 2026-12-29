/-
Main theorem of stage 3: several entries for external events, shared nesting also under
receivers, a first pair with events in both directions.

* `pairDel_sem`     : the program of the first pair means the real delivery in the system;
* `joinF_sem`       : one next multiplication keeps the meaning of programs;
* `product_equivF`  : the product and the system give the same states and outputs on every finite word.
-/
import FsmProduct.FullSystem

namespace Fsm

variable {Ev Env Out : Type}

/-! ### Meaning of a program inside the system -/

abbrev DelT (Ev Out : Type) := Nat → Ev → World Out × List Nat → World Out × List Nat

/-- What a program does with the states of all automata; a send is a real delivery `del`. -/
def ProgF.sem {St : Type} (view : St → Config → Config) (del : DelT Ev Out) :
    ProgF Ev Out St → World Out → St × World Out
  | .ret s,          w => (s, (view s w.1, w.2))
  | .out z k,        w => ProgF.sem view del k (w.1, w.2 ++ [z])
  | .ask k,          w => ProgF.sem view del (k w.1) w
  | .send s y e D k, w =>
    let r := del y e ((view s w.1, w.2), D)
    ProgF.sem view del (k r.2) r.1

/-- A program of the product of `l` asks only about automata outside of `l` and sends only to them. -/
def ProgF.Ok {St : Type} (l : List Nat) : ProgF Ev Out St → Prop
  | .ret _          => True
  | .out _ k        => k.Ok l
  | .ask k          => (∀ σ σ' : Config, (∀ b, b ∉ l → σ b = σ' b) → k σ = k σ') ∧ ∀ σ, (k σ).Ok l
  | .send _ y _ _ k => y ∉ l ∧ ∀ D, (k D).Ok l

/-- The view: states of the members of `l` come from the product, the others from outside. -/
structure ViewF {St : Type} (l : List Nat) (view : St → Config → Config) : Prop where
  other : ∀ s ext b, b ∉ l → view s ext b = ext b
  own   : ∀ s ext ext' b, b ∈ l → view s ext b = view s ext' b

section
variable {St : Type} {l : List Nat} {view : St → Config → Config}

theorem ViewF.stale (h : ViewF l view) (s : St) {σ σ' : Config}
    (hs : ∀ b, b ∉ l → σ b = σ' b) : view s σ = view s σ' := by
  funext b
  by_cases hb : b ∈ l
  · exact h.own _ _ _ _ hb
  · rw [h.other _ _ _ hb, h.other _ _ _ hb, hs b hb]

theorem ViewF.keep (h : ViewF l view) (s : St) {σ σ' : Config}
    (hs : ∀ b ∈ l, σ' b = view s σ b) : view s σ' = σ' := by
  funext b
  by_cases hb : b ∈ l
  · rw [hs b hb]; exact h.own _ _ _ _ hb
  · exact h.other _ _ _ hb

theorem semF_stale (h : ViewF l view) (del : DelT Ev Out) (p : ProgF Ev Out St) (hp : p.Ok l) :
    ∀ (σ σ' : Config) (o : List Out), (∀ b, b ∉ l → σ b = σ' b) →
      p.sem view del (σ, o) = p.sem view del (σ', o) := by
  induction p with
  | ret s => intro σ σ' o hs; simp only [ProgF.sem]; rw [h.stale s hs]
  | out z k ih => intro σ σ' o hs; exact ih hp σ σ' _ hs
  | ask k ih => intro σ σ' o hs; simp only [ProgF.sem]; rw [hp.1 σ σ' hs]; exact ih _ (hp.2 σ') σ σ' o hs
  | send s y e D k ih => intro σ σ' o hs; simp only [ProgF.sem]; rw [h.stale s hs]

/-- The states of the product may be written into the world before the program. -/
theorem semF_view (h : ViewF l view) (del : DelT Ev Out) (p : ProgF Ev Out St) (hp : p.Ok l)
    (s : St) (σ : Config) (o : List Out) : p.sem view del (view s σ, o) = p.sem view del (σ, o) :=
  semF_stale h del p hp _ _ o (fun b hb => h.other s σ b hb)

theorem semF_acts (h : ViewF l view) (del : DelT Ev Out) (s : St) (k : ProgF Ev Out St) (hk : k.Ok l)
    (as : List (Act Ev Out))
    (hfar : ∀ y e', Act.send y e' ∈ as → ∀ e p, ∀ b ∈ l, (del y e p).1.1 b = p.1.1 b) :
    ∀ (σ : Config) (o : List Out), (ProgF.acts s as k).sem view del (σ, o) =
      k.sem view del (as.foldl (act (newDel del)) (view s σ, o)) := by
  induction as with
  | nil => intro σ o; exact (semF_view h del k hk s σ o).symm
  | cons a as ih =>
    intro σ o
    have ih := ih (fun y e' hy => hfar y e' (List.mem_cons_of_mem _ hy))
    cases a with
    | out z => exact ih σ _
    | send y e =>
      simp only [ProgF.acts, ProgF.sem, List.foldl_cons, act, newDel]
      generalize hw : (del y e ((view s σ, o), [])).1 = w
      have hv : view s w.1 = w.1 := h.keep s (σ := σ) (fun b hb => by
        rw [← hw]; exact hfar y e (List.mem_cons_self ..) e _ b hb)
      have := ih w.1 w.2
      rw [hv] at this
      exact this

theorem actsF_ok (s : St) (k : ProgF Ev Out St) (hk : k.Ok l) (as : List (Act Ev Out))
    (h : ∀ y e', Act.send y e' ∈ as → y ∉ l) : (ProgF.acts s as k).Ok l := by
  induction as with
  | nil => exact hk
  | cons a as ih =>
    have ih := ih (fun y e' hy => h y e' (List.mem_cons_of_mem _ hy))
    cases a with
    | out z => exact ih
    | send y e => exact ⟨h y e (List.mem_cons_self ..), fun _ => ih⟩

theorem semF_sendAll (h : ViewF l view) (del : DelT Ev Out) (s : St) (e : Ev) (k : List Nat → ProgF Ev Out St)
    (hk : ∀ D, (k D).Ok l) (cs : List Nat)
    (hfar : ∀ y ∈ cs, ∀ e p, ∀ b ∈ l, (del y e p).1.1 b = p.1.1 b) :
    ∀ (D : List Nat) (σ : Config) (o : List Out), (ProgF.sendAll s e cs D k).sem view del (σ, o) =
      let r := cs.foldl (fun p c => del c e p) ((view s σ, o), D)
      (k r.2).sem view del r.1 := by
  induction cs with
  | nil => intro D σ o; exact (semF_view h del (k D) (hk D) s σ o).symm
  | cons c cs ih =>
    intro D σ o
    have ih := ih (fun y hy => hfar y (List.mem_cons_of_mem _ hy))
    simp only [ProgF.sendAll, ProgF.sem, List.foldl_cons]
    generalize hw : del c e ((view s σ, o), D) = p
    have hv : view s p.1.1 = p.1.1 := h.keep s (σ := σ) (fun b hb => by
      rw [← hw]; exact hfar c (List.mem_cons_self ..) e _ b hb)
    have := ih p.2 p.1.1 p.1.2
    rw [hv] at this
    exact this

theorem sendAllF_ok (s : St) (e : Ev) (k : List Nat → ProgF Ev Out St) (hk : ∀ D, (k D).Ok l) (cs : List Nat)
    (h : ∀ y ∈ cs, y ∉ l) : ∀ D, (ProgF.sendAll s e cs D k).Ok l := by
  induction cs with
  | nil => intro D; exact hk D
  | cons c cs ih =>
    intro D
    exact ⟨h c (List.mem_cons_self ..), fun D' => ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) D'⟩

end

theorem upd_self {σ : Config} {x q : Nat} (h : σ x = q) : upd σ x q = σ := by
  funext b; unfold upd; split
  · next hb => rw [hb, h]
  · rfl

theorem exec_none {S : SysA Ev Env Out} {env : Env} {del : Nat → Ev → World Out → World Out} {a : Nat}
    {e : Ev} {w : World Out} (h : (S.aut a).find ⟨e, env⟩ (w.1 a) w.1 = none) : S.exec env del a e w = w := by
  unfold Sys.exec; rw [h]

theorem exec_some {S : SysA Ev Env Out} {env : Env} {del : Nat → Ev → World Out → World Out} {a : Nat}
    {e : Ev} {w : World Out} {t} (h : (S.aut a).find ⟨e, env⟩ (w.1 a) w.1 = some t) :
    S.exec env del a e w = t.outputs.foldl (act del) (upd w.1 a t.target, w.2) := by
  unfold Sys.exec; rw [h]

theorem active_cases {S : SysA Ev Env Out} {σ : Config} {r z : Nat} (h : Active (S.at r) σ z) :
    z = r ∨ ∃ p, Active (S.at r) σ p ∧ z ∈ S.nest σ p := by
  cases h with
  | root => exact Or.inl rfl
  | @nested p _ hp hc => exact Or.inr ⟨p, hp, hc⟩

/-! ### The next multiplications -/

/-- What is needed about the new automaton `x` and deliveries. -/
structure NewF (S : SysA Ev Env Out) (l : List Nat) (x : Nat) (env : Env) (del : DelT Ev Out) : Prop where
  fresh  : x ∉ l
  far    : ∀ y, y ∉ l ++ [x] → ∀ e p, ∀ b ∈ l ++ [x], (del y e p).1.1 b = p.1.1 b
  unfold_ : ∀ e p, del x e p = if x ∈ p.2 then p else
    ((S.aut x).nested (p.1.1 x)).foldl (fun p c => del c e p) (S.exec env (newDel del) x e p.1, x :: p.2)
  sends  : ∀ y, S.Sends x y → y ∉ l ++ [x]
  nested : ∀ s, ∀ c ∈ (S.aut x).nested s, c ∉ l ++ [x]

section
variable {S : SysA Ev Env Out} {l : List Nat} {P : OpenF Ev Env Out} {x : Nat} {env : Env}
  {del : DelT Ev Out}

theorem viewF_mul (hV : ViewF l P.view) (hx : x ∉ l) :
    ViewF (l ++ [x]) (fun (s : P.State × Nat) ext => P.view s.1 (upd ext x s.2)) where
  other := fun s ext b hb => by
    simp only [List.mem_append, List.mem_singleton, not_or] at hb
    show P.view s.1 (upd ext x s.2) b = ext b
    rw [hV.other _ _ _ hb.1, upd_other _ _ hb.2]
  own := fun s ext ext' b hb => by
    show P.view s.1 (upd ext x s.2) b = P.view s.1 (upd ext' x s.2) b
    rcases List.mem_append.1 hb with hb | hb
    · exact hV.own _ _ _ _ hb
    · rw [List.mem_singleton.1 hb, hV.other _ _ _ hx, hV.other _ _ _ hx, upd_same, upd_same]

theorem viewF_upd (hV : ViewF l P.view) (hx : x ∉ l) (p : P.State) (σ : Config) (q q' : Nat) :
    P.view p (upd σ x q') = upd (P.view p (upd σ x q)) x q' := by
  funext b
  by_cases hbx : b = x
  · rw [hbx, upd_same, hV.other _ _ _ hx, upd_same]
  · rw [upd_other _ _ hbx]
    by_cases hb : b ∈ l
    · exact hV.own _ _ _ _ hb
    · rw [hV.other _ _ _ hb, hV.other _ _ _ hb, upd_other _ _ hbx, upd_other _ _ hbx]

theorem reactNewF_ok (hV : ViewF l P.view) (hN : NewF S l x env del) (i : Input Ev Env)
    (p : P.State) (q : Nat) (k : Nat → ProgF Ev Out (P.State × Nat))
    (hk : ∀ q', (k q').Ok (l ++ [x])) : (P.reactNew x (S.aut x) i p q k).Ok (l ++ [x]) := by
  refine ⟨fun σ σ' h => ?_, fun σ => ?_⟩
  · have : P.view p (upd σ x q) = P.view p (upd σ' x q) := by
      refine hV.stale p (fun b hb => ?_)
      by_cases hbx : b = x
      · rw [hbx, upd_same, upd_same]
      · rw [upd_other _ _ hbx, upd_other _ _ hbx]; exact h b (by simp [hb, hbx])
    simp only [this]
  · dsimp only
    split
    · exact hk q
    · next t ht => exact actsF_ok _ _ (hk _) _ (fun y e' hy => hN.sends y (sends_of_find ht hy))

theorem reactNewF_sem (hV : ViewF l P.view) (hN : NewF S l x env del) (e : Ev)
    (p : P.State) (q : Nat) (k : Nat → ProgF Ev Out (P.State × Nat))
    (hk : ∀ q', (k q').Ok (l ++ [x])) (σ : Config) (o : List Out) :
    (P.reactNew x (S.aut x) ⟨e, env⟩ p q k).sem (P.mul x (S.aut x)).view del (σ, o) =
      let w := S.exec env (newDel del) x e (P.view p (upd σ x q), o)
      (k (w.1 x)).sem (P.mul x (S.aut x)).view del w := by
  have hV' := viewF_mul hV hN.fresh
  have hq : P.view p (upd σ x q) x = q := by rw [hV.other _ _ _ hN.fresh, upd_same]
  simp only [OpenF.reactNew, ProgF.sem]
  cases hf : (S.aut x).find ⟨e, env⟩ q (P.view p (upd σ x q)) with
  | none =>
    rw [exec_none (by simp only [hq]; exact hf)]
    simp only [hq]
    exact (semF_view hV' del _ (hk q) (p, q) σ o).symm
  | some t =>
    rw [exec_some (by simp only [hq]; exact hf)]
    have hs : ∀ y e', Act.send y e' ∈ t.outputs → y ∉ l ++ [x] :=
      fun y e' hy => hN.sends y (sends_of_find hf hy)
    have hx' : (t.outputs.foldl (act (newDel del)) (upd (P.view p (upd σ x q)) x t.target, o)).1 x =
        t.target := by
      rw [foldl_keep x _ (fun c hc w => ?_)]
      · exact upd_same _ _ _
      · cases c with
        | out z => rfl
        | send y e' => exact hN.far y (hs y e' hc) e' (w, []) x (by simp)
    have h1 := semF_acts hV' del (p, t.target) _ (hk t.target) t.outputs
      (fun y e' hy e w b hb => hN.far y (hs y e' hy) e w b hb) σ o
    simp only [hx']
    rw [← viewF_upd hV hN.fresh p σ q t.target]
    exact h1

theorem joinF_ok (hV : ViewF l P.view) (hN : NewF S l x env del) (p : ProgF Ev Out P.State)
    (hp : p.Ok l) : ∀ q, (P.join x (S.aut x) env p q).Ok (l ++ [x]) := by
  induction p with
  | ret s => intro q; exact trivial
  | out z k ih => intro q; exact ih hp q
  | ask k ih =>
    intro q
    refine ⟨fun σ σ' h => ?_, fun σ => ih _ (hp.2 _) q⟩
    have : k (upd σ x q) = k (upd σ' x q) := by
      refine hp.1 _ _ (fun b hb => ?_)
      by_cases hbx : b = x
      · rw [hbx, upd_same, upd_same]
      · rw [upd_other _ _ hbx, upd_other _ _ hbx]; exact h b (by simp [hb, hbx])
    simp only [this]
  | send s y e D k ih =>
    intro q
    simp only [OpenF.join]
    split
    · split
      · exact ih D (hp.2 D) q
      · exact reactNewF_ok hV hN _ s q _ (fun q' =>
          sendAllF_ok _ e _ (fun D' => ih D' (hp.2 D') q') _ (hN.nested q) _)
    · next hyx => exact ⟨by simp [hp.1, hyx], fun D' => ih D' (hp.2 D') q⟩

/-- The program built by one multiplication does the same as the old one, where a send to `x` is
a real delivery to `x`. -/
theorem joinF_sem (hV : ViewF l P.view) (hN : NewF S l x env del)
    (p : ProgF Ev Out P.State) (hp : p.Ok l) : ∀ (q : Nat) (σ : Config) (o : List Out),
      (P.join x (S.aut x) env p q).sem (P.mul x (S.aut x)).view del (σ, o) =
        let r := p.sem P.view del (upd σ x q, o)
        ((r.1, r.2.1 x), r.2) := by
  have hxv : ∀ (s : P.State) (σ : Config) (q : Nat), P.view s (upd σ x q) x = q :=
    fun s σ q => by rw [hV.other _ _ _ hN.fresh, upd_same]
  induction p with
  | ret s =>
    intro q σ o
    simp only [OpenF.join, ProgF.sem]
    rw [hxv]; rfl
  | out z k ih => intro q σ o; exact ih hp q σ _
  | ask k ih => intro q σ o; exact ih _ (hp.2 _) q σ o
  | send s y e D k ih =>
    intro q σ o
    simp only [OpenF.join]
    by_cases hyx : y = x
    · subst hyx
      rw [if_pos rfl]
      have hV' := viewF_mul hV hN.fresh
      simp only [ProgF.sem]
      have hq : ((P.view s (upd σ y q), o), D).1.1 y = q := hxv s σ q
      rw [hN.unfold_ e, hq]
      by_cases hyD : y ∈ D
      · rw [if_pos hyD, if_pos hyD]
        have h := ih D (hp.2 D) q (P.view s (upd σ y q)) o
        rw [upd_self (hxv s σ q)] at h
        rw [← h]
        exact (semF_view hV' del _ (joinF_ok hV hN _ (hp.2 D) q) (s, q) σ o).symm
      · rw [if_neg hyD, if_neg hyD]
        rw [reactNewF_sem hV hN e s q _ (fun q' => sendAllF_ok _ e _
          (fun D' => joinF_ok hV hN _ (hp.2 D') q') _ (hN.nested q) _) σ o]
        have hkeepl : ∀ b ∈ l, (S.exec env (newDel del) y e (P.view s (upd σ y q), o)).1 b =
            P.view s (upd σ y q) b := by
          intro b hb
          refine exec_keep S env (by intro h; exact hN.fresh (h ▸ hb)) (fun c hc e w => ?_) e _
          exact hN.far c (hN.sends c hc) e (w, []) b (by simp [hb])
        simp only
        generalize S.exec env (newDel del) y e (P.view s (upd σ y q), o) = w at hkeepl ⊢
        have h1 := semF_sendAll hV' del (s, w.1 y) e (fun D' => P.join y (S.aut y) env (k D') (w.1 y))
          (fun D' => joinF_ok hV hN _ (hp.2 D') _) ((S.aut y).nested q)
          (fun c hc e p b hb => hN.far c (hN.nested q c hc) e p b hb) (y :: D) w.1 w.2
        have hview : P.view s (upd w.1 y (w.1 y)) = w.1 := by
          rw [upd_self rfl]
          exact hV.keep s (σ := upd σ y q) hkeepl
        simp only [hview] at h1
        refine Eq.trans h1 ?_
        have hxx : (((S.aut y).nested q).foldl (fun p c => del c e p) (w, y :: D)).1.1 y = w.1 y :=
          foldl_keepP y _ (fun c hc p => hN.far c (hN.nested q c hc) e p y (by simp)) _
        generalize ((S.aut y).nested q).foldl (fun p c => del c e p) (w, y :: D) = v at hxx ⊢
        have := ih v.2 (hp.2 _) (w.1 y) v.1.1 v.1.2
        rw [upd_self hxx] at this
        exact this
    · rw [if_neg hyx]
      simp only [ProgF.sem]
      have hyl : y ∉ l ++ [x] := by simp [hp.1, hyx]
      have hview : (P.mul x (S.aut x)).view (s, q) σ = P.view s (upd σ x q) := rfl
      rw [hview]
      have hxx := hN.far y hyl e ((P.view s (upd σ x q), o), D) x (by simp)
      rw [show ((P.view s (upd σ x q), o), D).1.1 x = q from hxv s σ q] at hxx
      generalize del y e ((P.view s (upd σ x q), o), D) = v at hxx ⊢
      have := ih v.2 (hp.2 _) q v.1.1 v.1.2
      rw [upd_self hxx] at this
      exact this

end

/-! ### The first pair -/

section
variable {S : SysA Ev Env Out} {a b : Nat} {env : Env} {del : DelT Ev Out}

theorem viewF_pair (a b : Nat) : ViewF [a, b] (pairView a b) where
  other := fun s ext c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
    show upd (upd ext a s.1) b s.2 c = ext c
    rw [upd_other _ _ hc.2, upd_other _ _ hc.1]
  own := fun s ext ext' c hc => by
    show upd (upd ext a s.1) b s.2 c = upd (upd ext' a s.1) b s.2 c
    by_cases hcb : c = b
    · rw [hcb, upd_same, upd_same]
    · rw [upd_other _ _ hcb, upd_other _ _ hcb]
      have hca : c = a := by simpa [hcb] using hc
      rw [hca, upd_same, upd_same]

theorem pairView_a (hab : a ≠ b) (s : Nat × Nat) (σ : Config) : pairView a b s σ a = s.1 := by
  show upd (upd σ a s.1) b s.2 a = _; rw [upd_other _ _ hab, upd_same]
theorem pairView_b (s : Nat × Nat) (σ : Config) : pairView a b s σ b = s.2 := upd_same _ _ _
theorem pairView_id (a b : Nat) (σ : Config) : pairView a b (σ a, σ b) σ = σ := by
  show upd (upd σ a (σ a)) b (σ b) = σ
  rw [upd_self (σ := σ) rfl, upd_self rfl]

/-- What the first pair needs about deliveries. -/
structure PairOk (S : SysA Ev Env Out) (a b : Nat) (env : Env) (del : DelT Ev Out) : Prop where
  ne      : a ≠ b
  far     : ∀ y, y ∉ [a, b] → ∀ e p, ∀ c ∈ [a, b], (del y e p).1.1 c = p.1.1 c
  unfold_ : ∀ x, x = a ∨ x = b → ∀ e p, del x e p = if x ∈ p.2 then p else
    ((S.aut x).nested (p.1.1 x)).foldl (fun p c => del c e p) (S.exec env (newDel del) x e p.1, x :: p.2)

/-- `dl` as a program does the real delivery of `e` to `y`. -/
def DelOk (a b : Nat) (del : DelT Ev Out) (dl : PairDel Ev Out) (y : Nat) (e : Ev) : Prop :=
  ∀ (D : List Nat) (s : Nat × Nat) (k : PairK Ev Out), (∀ s D, (k s D).Ok [a, b]) →
    (dl y e D s k).Ok [a, b] ∧
    ∀ σ o, (dl y e D s k).sem (pairView a b) del (σ, o) =
      let r := del y e ((pairView a b s σ, o), D)
      (k (r.1.1 a, r.1.1 b) r.2).sem (pairView a b) del r.1

theorem pairActs_sem (hab : a ≠ b) (dl : PairDel Ev Out) (k : Nat × Nat → ProgF Ev Out (Nat × Nat))
    (hk : ∀ s, (k s).Ok [a, b]) (as : List (Act Ev Out))
    (hdl : ∀ y e', Act.send y e' ∈ as → DelOk a b del dl y e') : ∀ s,
      (pairActs dl as s k).Ok [a, b] ∧
      ∀ σ o, (pairActs dl as s k).sem (pairView a b) del (σ, o) =
        let w := as.foldl (act (newDel del)) (pairView a b s σ, o)
        (k (w.1 a, w.1 b)).sem (pairView a b) del w := by
  induction as with
  | nil =>
    intro s
    refine ⟨hk s, fun σ o => ?_⟩
    simp only [pairActs, List.foldl_nil, pairView_a hab, pairView_b]
    exact (semF_view (viewF_pair a b) del _ (hk s) s σ o).symm
  | cons c as ih =>
    intro s
    have ih := ih (fun y e' hy => hdl y e' (List.mem_cons_of_mem _ hy))
    cases c with
    | out z => exact ⟨(ih s).1, fun σ o => (ih s).2 σ _⟩
    | send y e =>
      have h := hdl y e (List.mem_cons_self ..) [] s (fun s' _ => pairActs dl as s' k) (fun s' _ => (ih s').1)
      refine ⟨h.1, fun σ o => ?_⟩
      simp only [pairActs, List.foldl_cons, act, newDel]
      rw [h.2 σ o]
      simp only
      generalize del y e ((pairView a b s σ, o), []) = r
      have := (ih (r.1.1 a, r.1.1 b)).2 r.1.1 r.1.2
      rw [pairView_id] at this
      exact this

theorem pairAll_sem (hab : a ≠ b) (dl : PairDel Ev Out) (e : Ev) (k : PairK Ev Out)
    (hk : ∀ s D, (k s D).Ok [a, b]) (cs : List Nat) (hdl : ∀ y ∈ cs, DelOk a b del dl y e) : ∀ D s,
      (pairAll dl e cs D s k).Ok [a, b] ∧
      ∀ σ o, (pairAll dl e cs D s k).sem (pairView a b) del (σ, o) =
        let r := cs.foldl (fun p c => del c e p) ((pairView a b s σ, o), D)
        (k (r.1.1 a, r.1.1 b) r.2).sem (pairView a b) del r.1 := by
  induction cs with
  | nil =>
    intro D s
    refine ⟨hk s D, fun σ o => ?_⟩
    simp only [pairAll, List.foldl_nil, pairView_a hab, pairView_b]
    exact (semF_view (viewF_pair a b) del _ (hk s D) s σ o).symm
  | cons c cs ih =>
    intro D s
    have ih := ih (fun y hy => hdl y (List.mem_cons_of_mem _ hy))
    have h := hdl c (List.mem_cons_self ..) D s (fun s' D' => pairAll dl e cs D' s' k)
      (fun s' D' => (ih D' s').1)
    refine ⟨h.1, fun σ o => ?_⟩
    simp only [pairAll, List.foldl_cons]
    rw [h.2 σ o]
    simp only
    generalize del c e ((pairView a b s σ, o), D) = r
    have := (ih r.2 (r.1.1 a, r.1.1 b)).2 r.1.1 r.1.2
    rw [pairView_id] at this
    exact this

theorem pairExec_sem (hab : a ≠ b) (dl : PairDel Ev Out) (y : Nat) (hy : y = a ∨ y = b) (e : Ev)
    (hdl : ∀ x e', S.SendsOn y e x e' → DelOk a b del dl x e') (s : Nat × Nat)
    (k : Nat × Nat → ProgF Ev Out (Nat × Nat)) (hk : ∀ s, (k s).Ok [a, b]) :
    (pairExec a b (S.aut a) (S.aut b) env dl y e s k).Ok [a, b] ∧
    ∀ σ o, (pairExec a b (S.aut a) (S.aut b) env dl y e s k).sem (pairView a b) del (σ, o) =
      let w := S.exec env (newDel del) y e (pairView a b s σ, o)
      (k (w.1 a, w.1 b)).sem (pairView a b) del w := by
  have hm : (if y = a then S.aut a else S.aut b) = S.aut y := by
    rcases hy with rfl | rfl
    · rw [if_pos rfl]
    · rw [if_neg (Ne.symm hab)]
  have hst : ∀ σ, pairView a b s σ y = (if y = a then s.1 else s.2) := by
    intro σ
    rcases hy with rfl | rfl
    · rw [if_pos rfl, pairView_a hab]
    · rw [if_neg (Ne.symm hab), pairView_b]
  have hset : ∀ σ q, upd (pairView a b s σ) y q =
      pairView a b (if y = a then (q, s.2) else (s.1, q)) σ := by
    intro σ q
    rcases hy with rfl | rfl
    · rw [if_pos rfl]
      show upd (upd (upd σ y s.1) b s.2) y q = upd (upd σ y q) b s.2
      funext c; unfold upd
      by_cases h1 : c = y
      · subst h1; simp [hab]
      · by_cases h2 : c = b
        · subst h2; simp [h1]
        · simp [h1, h2]
    · rw [if_neg (Ne.symm hab)]
      show upd (upd (upd σ a s.1) y s.2) y q = upd (upd σ a s.1) y q
      funext c; unfold upd; split <;> rfl
  refine ⟨⟨fun σ σ' h => ?_, fun σ => ?_⟩, fun σ o => ?_⟩
  · have : pairView a b s σ = pairView a b s σ' := (viewF_pair a b).stale s h
    simp only [this]
  · dsimp only
    rw [hm]
    split
    · exact hk s
    · next t ht => exact (pairActs_sem hab dl k hk _ (fun x e' hx => hdl x e' (sendsOn_of_find ht hx)) _).1
  · simp only [pairExec, ProgF.sem, hm]
    cases hf : (S.aut y).find ⟨e, env⟩ (if y = a then s.1 else s.2) (pairView a b s σ) with
    | none =>
      rw [exec_none (by simp only [hst]; exact hf)]
      simp only [pairView_a hab, pairView_b]
      exact (semF_view (viewF_pair a b) del _ (hk s) s σ o).symm
    | some t =>
      rw [exec_some (by simp only [hst]; exact hf)]
      simp only [hset]
      exact (pairActs_sem hab dl k hk _ (fun x e' hx => hdl x e' (sendsOn_of_find hf hx)) _).2 σ o

/-- The program that delivers inside the pair does the real delivery, if the bound is
bigger than the rank of the event. -/
theorem pairDel_sem {rk : Nat → Ev → Nat} (hr : Ranked S rk) (hO : PairOk S a b env del)
    (ha : a ∈ S.ids) (hb : b ∈ S.ids) (f : Nat) : ∀ (y : Nat) (e : Ev),
      (y = a ∨ y = b → rk y e < f) → DelOk a b del (pairDel a b (S.aut a) (S.aut b) env f) y e := by
  have hout : ∀ y e, ¬ (y = a ∨ y = b) → ∀ (D : List Nat) (s : Nat × Nat) (k : PairK Ev Out),
      (∀ s D, (k s D).Ok [a, b]) →
      (ProgF.send s y e D (fun D' => k s D')).Ok [a, b] ∧
      ∀ σ o, (ProgF.send s y e D (fun D' => k s D')).sem (pairView a b) del (σ, o) =
        let r := del y e ((pairView a b s σ, o), D)
        (k (r.1.1 a, r.1.1 b) r.2).sem (pairView a b) del r.1 := by
    intro y e hy D s k hk
    have hyl : y ∉ [a, b] := by simpa using hy
    refine ⟨⟨hyl, fun D' => hk s D'⟩, fun σ o => ?_⟩
    simp only [ProgF.sem]
    have h1 := hO.far y hyl e ((pairView a b s σ, o), D) a (by simp)
    have h2 := hO.far y hyl e ((pairView a b s σ, o), D) b (by simp)
    rw [h1, h2]
    simp only [pairView_a hO.ne, pairView_b]
  induction f with
  | zero =>
    intro y e hf
    by_cases hy : y = a ∨ y = b
    · have := hf hy; omega
    · intro D s k hk
      simp only [pairDel, if_neg hy]; exact hout y e hy D s k hk
  | succ f ih =>
    intro y e hf D s k hk
    by_cases hy : y = a ∨ y = b
    · have hyi : y ∈ S.ids := by rcases hy with rfl | rfl <;> assumption
      have hrk := hf hy
      have hq : ∀ σ, pairView a b s σ y = (if y = a then s.1 else s.2) := by
        intro σ
        rcases hy with rfl | rfl
        · rw [if_pos rfl, pairView_a hO.ne]
        · rw [if_neg (Ne.symm hO.ne), pairView_b]
      have hnst : (if y = a then (S.aut a).nested s.1 else (S.aut b).nested s.2) =
          (S.aut y).nested (if y = a then s.1 else s.2) := by
        rcases hy with rfl | rfl
        · rw [if_pos rfl, if_pos rfl]
        · rw [if_neg (Ne.symm hO.ne), if_neg (Ne.symm hO.ne)]
      have hIn : ∀ z, (z = a ∨ z = b) → z ∈ S.ids := by rintro z (rfl | rfl) <;> assumption
      have hall := fun s' => pairAll_sem hO.ne (del := del) (pairDel a b (S.aut a) (S.aut b) env f) e k hk
        ((S.aut y).nested (if y = a then s.1 else s.2)) (fun c hc => ih c e (fun hc' => by
          have := hr.nest y hyi c (hIn c hc') _ hc e; omega)) (y :: D) s'
      have hexec := pairExec_sem (env := env) hO.ne (pairDel a b (S.aut a) (S.aut b) env f) y hy e
        (fun x e' hx => ih x e' (fun hx' => by
          have := hr.send y hyi x (hIn x hx') e e' hx; omega)) s
        (fun s' => pairAll (pairDel a b (S.aut a) (S.aut b) env f) e
          ((S.aut y).nested (if y = a then s.1 else s.2)) (y :: D) s' k) (fun s' => (hall s').1)
      simp only [pairDel, if_pos hy, hnst]
      by_cases hyD : y ∈ D
      · rw [if_pos hyD]
        refine ⟨hk s D, fun σ o => ?_⟩
        rw [hO.unfold_ y hy e, if_pos hyD]
        simp only [pairView_a hO.ne, pairView_b]
        exact (semF_view (viewF_pair a b) del _ (hk s D) s σ o).symm
      · rw [if_neg hyD]
        refine ⟨hexec.1, fun σ o => ?_⟩
        rw [hexec.2 σ o, hO.unfold_ y hy e, if_neg hyD]
        simp only [hq]
        generalize S.exec env (newDel del) y e (pairView a b s σ, o) = w
        have := (hall (w.1 a, w.1 b)).2 w.1 w.2
        rw [pairView_id] at this
        exact this
    · simp only [pairDel, if_neg hy]; exact hout y e hy D s k hk

end

/-! ### The chain of products -/

open Classical in
/-- What is known about the product `P` of the automata of `l`. -/
structure GoodF (S : SysA Ev Env Out) (depth : Nat) (l : List Nat) (P : OpenF Ev Env Out) : Prop where
  ids  : P.ids = l
  view : ViewF l P.view
  pend : ∀ r ∈ S.ids, ∀ s ext y, y ∉ l → (y ∈ P.pend r s ↔ y = r ∨
    ∃ z ∈ l, Active (S.at r) (P.view s ext) z ∧ y ∈ (S.aut z).nested (P.view s ext z))
  ok   : ∀ s r i, (P.react s r i).Ok l
  sem  : ∀ s r i, r ∈ S.ids → ∀ σ o, ((P.react s r i).sem P.view (S.del i.env depth) (σ, o)).2 =
    S.reactAll depth i (l.reverse.filter (fun a => decide (Active (S.at r) (P.view s σ) a)))
      (P.view s σ, o)

theorem goodF_pair (S : SysA Ev Env Out) (depth : Nat) {a b : Nat} {rk : Nat → Ev → Nat}
    (hr : Ranked S rk) (hrk : ∀ x ∈ S.ids, ∀ e, rk x e < depth)
    (hO : ∀ env, PairOk S a b env (S.del env depth)) (hab : a ≠ b) (ha : a ∈ S.ids) (hb : b ∈ S.ids)
    (hpa : ∀ p ∈ S.ids, ∀ s, a ∉ (S.aut p).nested s)
    (hpb : ∀ p ∈ S.ids, ∀ s, b ∈ (S.aut p).nested s → p = a) :
    GoodF S depth [a, b] (OpenF.pair depth a b (S.aut a) (S.aut b)) := by
  classical
  have hacta : ∀ r ∈ S.ids, ∀ σ, Active (S.at r) σ a ↔ r = a := by
    intro r hr σ
    constructor
    · intro h
      rcases active_cases h with h | ⟨p, hp, hc⟩
      · exact h.symm
      · exact absurd (mem_nest.1 hc).1 (hpa p (Active.mem_ids (S := S.at r) hr hp) _)
    · intro h; subst h; exact Active.root (S := S.at r)
  have hactb : ∀ r ∈ S.ids, ∀ (s : Nat × Nat) σ,
      Active (S.at r) (pairView a b s σ) b ↔ b ∈ pendFirst a (S.aut a) r s.1 := by
    intro r hr s σ
    unfold pendFirst
    constructor
    · intro h
      rcases active_cases h with h | ⟨p, hp, hc⟩
      · rw [← h, if_neg (Ne.symm hab)]; exact List.mem_singleton.2 rfl
      · have hpa' := hpb p (Active.mem_ids (S := S.at r) hr hp) _ (mem_nest.1 hc).1
        subst hpa'
        rw [if_pos ((hacta r hr _).1 hp)]
        have := (mem_nest.1 hc).1
        rwa [pairView_a hab] at this
    · intro h
      split at h
      · next hra =>
        refine Active.nested (S := S.at r) ((hacta r hr _).2 hra) ?_
        refine mem_nest.2 ⟨?_, hb⟩
        show b ∈ (S.aut a).nested (pairView a b s σ a)
        rw [pairView_a hab]; exact h
      · rw [List.mem_singleton.1 h]; exact Active.root (S := S.at r)
  have hdl : ∀ env y e, DelOk a b (S.del env depth) (pairDel a b (S.aut a) (S.aut b) env depth) y e :=
    fun env y e => pairDel_sem hr (hO env) ha hb depth y e (by
      rintro (rfl | rfl)
      · exact hrk _ ha e
      · exact hrk _ hb e)
  have hfirst : ∀ (r : Nat) (i : Input Ev Env) s',
      (if r = a then pairExec a b (S.aut a) (S.aut b) i.env
        (pairDel a b (S.aut a) (S.aut b) i.env depth) a i.event s' (.ret (Ev := Ev) (Out := Out)) else .ret s').Ok [a, b] ∧
      ∀ σ o, ((if r = a then pairExec a b (S.aut a) (S.aut b) i.env
        (pairDel a b (S.aut a) (S.aut b) i.env depth) a i.event s' .ret else .ret s').sem
          (pairView a b) (S.del i.env depth) (σ, o)).2 =
        if r = a then S.exec i.env (S.sendA i.env depth) a i.event (pairView a b s' σ, o)
        else (pairView a b s' σ, o) := by
    intro r i s'
    split
    · have h := pairExec_sem (env := i.env) (S := S) hab (pairDel a b (S.aut a) (S.aut b) i.env depth) a (Or.inl rfl) i.event
        (fun x e' _ => hdl i.env x e') s' ProgF.ret (fun _ => trivial)
      refine ⟨h.1, fun σ o => ?_⟩
      rw [h.2 σ o, sendA_del]
      simp only [ProgF.sem, pairView_id]
    · exact ⟨trivial, fun σ o => rfl⟩
  refine ⟨rfl, viewF_pair a b, ?_, ?_, ?_⟩
  · intro r hri s ext y hy
    have hy' : y ≠ a ∧ y ≠ b := by simpa using hy
    have hpf : y ∈ pendFirst a (S.aut a) r s.1 ↔ y = r ∨ (r = a ∧ y ∈ (S.aut a).nested s.1) := by
      unfold pendFirst
      by_cases hra : r = a
      · rw [if_pos hra]
        exact ⟨fun h => Or.inr ⟨hra, h⟩, fun h => h.elim (fun h => absurd (h.trans hra) hy'.1) (·.2)⟩
      · rw [if_neg hra, List.mem_singleton]
        exact ⟨Or.inl, fun h => h.elim id (fun h => absurd h.1 hra)⟩
    have hrhs : (∃ z ∈ [a, b], Active (S.at r) (pairView a b s ext) z ∧
        y ∈ (S.aut z).nested (pairView a b s ext z)) ↔
        (r = a ∧ y ∈ (S.aut a).nested s.1) ∨
        (b ∈ pendFirst a (S.aut a) r s.1 ∧ y ∈ (S.aut b).nested s.2) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        pairView_a hab, pairView_b, hacta r hri, hactb r hri]
    show y ∈ (if _ then _ else _) ↔ y = r ∨ ∃ z ∈ [a, b], Active (S.at r) (pairView a b s ext) z ∧
        y ∈ (S.aut z).nested (pairView a b s ext z)
    rw [hrhs]
    by_cases hbp : b ∈ pendFirst a (S.aut a) r s.1
    · rw [if_pos hbp, List.mem_filter, List.mem_append, hpf]
      have : decide (y ∉ [a, b]) = true := by simpa using hy'
      simp only [this, and_true, hbp, true_and, or_assoc]
    · rw [if_neg hbp, hpf]; simp only [hbp, false_and, or_false]
  · intro s r i
    show (if _ then _ else _ : ProgF Ev Out (Nat × Nat)).Ok [a, b]
    split
    · exact (pairExec_sem (env := i.env) (S := S) hab _ b (Or.inr rfl) i.event
        (fun x e' _ => hdl i.env x e') s _ (fun s' => (hfirst r i s').1)).1
    · exact (hfirst r i s).1
  · intro s r i hri σ o
    show (ProgF.sem (pairView a b) _ (if _ then _ else _) (σ, o)).2 = S.reactAll depth i
      ([b, a].filter (fun c => decide (Active (S.at r) (pairView a b s σ) c))) (pairView a b s σ, o)
    have hfa : ∀ w, S.reactAll depth i ([a].filter
        (fun c => decide (Active (S.at r) (pairView a b s σ) c))) w =
        if r = a then S.exec i.env (S.sendA i.env depth) a i.event w else w := by
      intro w
      by_cases hra : r = a
      · rw [if_pos hra, List.filter_cons_of_pos (by simpa using (hacta r hri _).2 hra)]; rfl
      · rw [if_neg hra, List.filter_cons_of_neg (by simpa using fun h => hra ((hacta r hri _).1 h))]; rfl
    by_cases hbp : b ∈ pendFirst a (S.aut a) r s.1
    · rw [if_pos hbp, List.filter_cons_of_pos (by simpa using (hactb r hri s σ).2 hbp)]
      have h := pairExec_sem (env := i.env) (S := S) hab (pairDel a b (S.aut a) (S.aut b) i.env depth) b
        (Or.inr rfl) i.event (fun x e' _ => hdl i.env x e') s _ (fun s' => (hfirst r i s').1)
      rw [h.2 σ o]
      simp only
      show _ = S.reactAll depth i _ (S.exec i.env (S.sendA i.env depth) b i.event (pairView a b s σ, o))
      rw [hfa, sendA_del]
      generalize S.exec i.env (newDel (S.del i.env depth)) b i.event (pairView a b s σ, o) = w
      have := (hfirst r i (w.1 a, w.1 b)).2 w.1 w.2
      rw [pairView_id, sendA_del] at this
      exact this
    · rw [if_neg hbp, List.filter_cons_of_neg (by simpa using fun h => hbp ((hactb r hri s σ).1 h)), hfa]
      exact (hfirst r i s).2 σ o

theorem goodF_mul {S : SysA Ev Env Out} {depth : Nat} {l : List Nat} {P : OpenF Ev Env Out}
    (hP : GoodF S depth l P) {x : Nat} (hx : x ∉ l) (hxi : x ∈ S.ids) (hl : Closed S l)
    (hxp : ∀ p ∈ S.ids, ∀ s, x ∈ (S.aut p).nested s → p ∈ l)
    (hN : ∀ env, NewF S l x env (S.del env depth)) : GoodF S depth (l ++ [x]) (P.mul x (S.aut x)) := by
  classical
  have hV := hP.view
  have hxv : ∀ (p : P.State) (ext : Config) (q : Nat), P.view p (upd ext x q) x = q :=
    fun p ext q => by rw [hV.other _ _ _ hx, upd_same]
  have hact : ∀ r ∈ S.ids, ∀ (p : P.State) (ext : Config),
      x ∈ P.pend r p ↔ Active (S.at r) (P.view p ext) x := by
    intro r hr p ext
    rw [hP.pend r hr p ext x hx]
    constructor
    · rintro (h | ⟨z, _, ha, hn⟩)
      · rw [h]; exact Active.root (S := S.at r)
      · exact Active.nested (S := S.at r) ha (mem_nest.2 ⟨hn, hxi⟩)
    · intro ha
      rcases active_cases ha with h | ⟨p', hp, hc⟩
      · exact Or.inl h
      · exact Or.inr ⟨p', hxp p' (Active.mem_ids (S := S.at r) hr hp) _ (mem_nest.1 hc).1, hp,
          (mem_nest.1 hc).1⟩
  refine ⟨by simp [OpenF.mul, hP.ids], viewF_mul hV hx, ?_, ?_, ?_⟩
  · intro r hr s ext y hy
    have hy' := hy
    simp only [List.mem_append, List.mem_singleton, not_or] at hy'
    show y ∈ (if x ∈ P.pend r s.1 then _ else _) ↔ y = r ∨ ∃ z ∈ l ++ [x],
      Active (S.at r) (P.view s.1 (upd ext x s.2)) z ∧
        y ∈ (S.aut z).nested (P.view s.1 (upd ext x s.2) z)
    have hold := hP.pend r hr s.1 (upd ext x s.2) y hy'.1
    have hsplit : (∃ z ∈ l ++ [x], Active (S.at r) (P.view s.1 (upd ext x s.2)) z ∧
        y ∈ (S.aut z).nested (P.view s.1 (upd ext x s.2) z)) ↔
        (∃ z ∈ l, Active (S.at r) (P.view s.1 (upd ext x s.2)) z ∧
          y ∈ (S.aut z).nested (P.view s.1 (upd ext x s.2) z)) ∨
        (x ∈ P.pend r s.1 ∧ y ∈ (S.aut x).nested s.2) := by
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, hxv,
        hact r hr s.1 (upd ext x s.2)]
    rw [hsplit]
    by_cases hc : x ∈ P.pend r s.1
    · rw [if_pos hc, List.mem_filter, List.mem_append, hold, hP.ids]
      have : decide (y ∉ l ++ [x]) = true := by simpa using hy'
      simp only [this, and_true, hc, true_and, or_assoc]
    · rw [if_neg hc, hold]; simp only [hc, false_and, or_false]
  · intro s r i
    show (if _ then _ else _ : ProgF Ev Out (P.State × Nat)).Ok _
    split
    · exact reactNewF_ok hV (hN i.env) i _ _ _ (fun q' => joinF_ok hV (hN i.env) _ (hP.ok _ _ _) q')
    · exact joinF_ok hV (hN i.env) _ (hP.ok _ _ _) _
  · intro s r i hr σ o
    show (ProgF.sem (P.mul x (S.aut x)).view (S.del i.env depth) (if _ then _ else _) (σ, o)).2 =
      S.reactAll depth i ((l ++ [x]).reverse.filter
        (fun a => decide (Active (S.at r) (P.view s.1 (upd σ x s.2)) a)))
        (P.view s.1 (upd σ x s.2), o)
    rw [show (l ++ [x]).reverse = x :: l.reverse by simp, List.filter_cons]
    by_cases hc : x ∈ P.pend r s.1
    · have ha := (hact r hr s.1 (upd σ x s.2)).1 hc
      simp only [hc, if_true, ha, decide_true]
      rw [reactNewF_sem hV (hN i.env) i.event s.1 s.2 _
        (fun q' => joinF_ok hV (hN i.env) _ (hP.ok _ _ _) q') σ o]
      have hkeep : ∀ b ∈ l, (S.exec i.env (newDel (S.del i.env depth)) x i.event
          (P.view s.1 (upd σ x s.2), o)).1 b = P.view s.1 (upd σ x s.2) b := by
        intro b hb
        refine exec_keep S i.env (by intro h; exact hx (h ▸ hb)) (fun c hc e w => ?_) _ _
        exact (hN i.env).far c ((hN i.env).sends c hc) e (w, []) b (by simp [hb])
      show _ = S.reactAll depth i _ (S.exec i.env (S.sendA i.env depth) x i.event
          (P.view s.1 (upd σ x s.2), o))
      rw [sendA_del]
      simp only
      generalize S.exec i.env (newDel (S.del i.env depth)) x i.event
          (P.view s.1 (upd σ x s.2), o) = w at hkeep ⊢
      have hjs := joinF_sem hV (hN i.env) (P.react s.1 r i) (hP.ok _ _ _) (w.1 x) w.1 w.2
      rw [upd_self rfl] at hjs
      have hs := hP.sem s.1 r i hr w.1 w.2
      rw [hV.keep s.1 (σ := upd σ x s.2) hkeep] at hs
      have hf : l.reverse.filter (fun a => decide (Active (S.at r) (P.view s.1 (upd σ x s.2)) a)) =
          l.reverse.filter (fun a => decide (Active (S.at r) w.1 a)) := by
        refine List.filter_congr (fun a ha => ?_)
        have hal := List.mem_reverse.1 ha
        rw [decide_eq_decide]
        exact ⟨active_congr (S := S.at r) hr hl (fun b hb => (hkeep b hb).symm) hal,
          active_congr (S := S.at r) hr hl hkeep hal⟩
      rw [hf]
      refine Eq.trans (congrArg Prod.snd hjs) ?_
      exact hs
    · have ha : ¬ Active (S.at r) (P.view s.1 (upd σ x s.2)) x := fun h => hc ((hact r hr _ _).2 h)
      simp only [hc, if_false, ha, decide_false, Bool.false_eq_true]
      rw [joinF_sem hV (hN i.env) (P.react s.1 r i) (hP.ok _ _ _) s.2 σ o]
      exact hP.sem s.1 r i hr (upd σ x s.2) o

/-- The chain of products has the facts for all automata of the order. -/
theorem goodF_product (S : SysA Ev Env Out) (a b : Nat) (rest : List Nat)
    (hord : IsOrder S (a :: b :: rest)) (h1 : Req1 S (a :: b :: rest)) (h2 : Req2P S (a :: b :: rest))
    (hcb : NoCallback S a b) (depth : Nat) (hdepth : S.ids.length + 4 ≤ depth) :
    GoodF S depth (a :: b :: rest) (S.productF depth a b rest) := by
  obtain ⟨rk, hr, hrk'⟩ := ranked_of_noCallback hord h1 h2 hcb
  have hrk : ∀ x ∈ S.ids, ∀ e, rk x e < depth := fun x hx e => Nat.lt_of_lt_of_le (hrk' x hx e) hdepth
  have hab : a ≠ b := by have := hord.1; intro h; subst h; simp at this
  have ha : a ∈ S.ids := (hord.2 a).1 (by simp)
  have hb : b ∈ S.ids := (hord.2 b).1 (by simp)
  have hia : (a :: b :: rest).idxOf a = 0 := by simp
  have hib : (a :: b :: rest).idxOf b = 1 := by
    rw [List.idxOf_cons, beq_eq_false_iff_ne.2 hab]; simp
  -- positions: members of a first part stand before all the others
  have pre : ∀ (l todo : List Nat), a :: b :: rest = l ++ todo → ∀ c ∈ l, ∀ y, y ∉ l →
      (a :: b :: rest).idxOf c < (a :: b :: rest).idxOf y := by
    intro l todo he c hc y hy
    rw [he, List.idxOf_append, List.idxOf_append, if_pos hc, if_neg hy]
    have := List.idxOf_lt_length_of_mem hc
    omega
  have far : ∀ (l todo : List Nat), a :: b :: rest = l ++ todo → b ∈ l → ∀ env y, y ∉ l → ∀ e p,
      ∀ c ∈ l, (S.del env depth y e p).1.1 c = p.1.1 c := by
    intro l todo he hbl env y hy e p c hc
    refine del_keep hord h1 h2 env depth (fun _ => ⟨?_, pre l todo he c hc y hy⟩) e p
    have := pre l todo he b hbl y hy
    omega
  have key : ∀ (todo l : List Nat) (P : OpenF Ev Env Out), GoodF S depth l P → a ∈ l → b ∈ l →
      a :: b :: rest = l ++ todo →
      GoodF S depth (a :: b :: rest) (todo.foldl (fun P x => P.mul x (S.aut x)) P) := by
    intro todo
    induction todo with
    | nil => intro l P hP _ _ he; rw [he, List.append_nil]; exact hP
    | cons x todo ih =>
      intro l P hP hal hbl he
      have hnd : (l ++ x :: todo).Nodup := he ▸ hord.1
      have hxl : x ∉ l := fun h =>
        (List.pairwise_append.1 hnd).2.2 x h x (List.mem_cons_self ..) rfl
      have hxi : x ∈ S.ids := (hord.2 x).1 (by rw [he]; simp)
      have he' : a :: b :: rest = (l ++ [x]) ++ todo := by simp [he]
      have hx2 : 2 ≤ (a :: b :: rest).idxOf x := by
        have := pre l _ he b hbl x hxl; omega
      -- who stands before a member of `l` (or before `x`) is in `l`
      have hin : ∀ p c, Before (a :: b :: rest) p c → (c ∈ l ∨ c = x) → p ∈ l := by
        intro p c hpc hc
        apply Classical.byContradiction
        intro hp
        unfold Before at hpc
        rcases hc with hc | hc
        · have := pre l _ he c hc p hp; omega
        · subst hc
          by_cases hpx : p = c
          · subst hpx; omega
          · have := pre (l ++ [c]) todo he' c (by simp) p (by simp [hp, hpx]); omega
      -- who stands after `x` is not in the new product
      have hout : ∀ y, (y ∈ S.ids → (a :: b :: rest).idxOf x < (a :: b :: rest).idxOf y) → y ∉ l ++ [x] := by
        intro y hxy hy
        have hyi : y ∈ S.ids := (hord.2 y).1 (by rw [he']; exact List.mem_append_left _ hy)
        have hlt := hxy hyi
        rcases List.mem_append.1 hy with hy | hy
        · have := pre l _ he y hy x hxl; omega
        · rw [List.mem_singleton.1 hy] at hlt; omega
      refine ih (l ++ [x]) (P.mul x (S.aut x)) (goodF_mul hP hxl hxi ?_ ?_ (fun env => ?_))
        (by simp [hal]) (by simp [hbl]) he'
      · exact fun p hp s c hc hci hcl => hin p c (h1 p hp s c hc hci) (Or.inl hcl)
      · exact fun p hp s hc => hin p x (h1 p hp s x hc hxi) (Or.inr rfl)
      · exact ⟨hxl, far (l ++ [x]) todo he' (by simp [hbl]) env,
          fun e p => del_unfold hr env depth hrk e p x hxi,
          fun y hy => hout y (fun hyi => h2.later hxi hyi hx2 hord hy),
          fun s c hc => hout c (fun hci => h1 x hxi s c hc hci)⟩
  refine key rest [a, b] _ (goodF_pair S depth hr hrk (fun env => ⟨hab, ?_, ?_⟩) hab ha hb ?_ ?_)
    (by simp) (by simp) rfl
  · exact far [a, b] rest rfl (by simp) env
  · intro x hx e p
    exact del_unfold hr env depth hrk e p x (by rcases hx with rfl | rfl <;> assumption)
  · intro p hp s hc
    have := h1 p hp s a hc ha
    unfold Before at this; omega
  · intro p hp s hc
    have := h1 p hp s b hc hb
    unfold Before at this
    exact idxOf_inj ((hord.2 p).2 hp) (by omega)

/-- When all automata are in the product, a program can be run alone. -/
theorem runF_sem {St : Type} {l : List Nat} {view : St → Config → Config} (h : ViewF l view)
    (del : DelT Ev Out) (hno : ∀ y, y ∉ l → ∀ e p, del y e p = p) (ext : Config)
    (p : ProgF Ev Out St) (hp : p.Ok l) : ∀ (σ : Config) (o : List Out), (∀ b, b ∉ l → σ b = ext b) →
      p.sem view del (σ, o) = ((p.run ext).1, (view (p.run ext).1 ext, o ++ (p.run ext).2)) := by
  induction p with
  | ret s => intro σ o hs; simp only [ProgF.sem, ProgF.run, List.append_nil]; rw [h.stale s hs]
  | out z k ih =>
    intro σ o hs
    simp only [ProgF.sem, ProgF.run]
    rw [ih hp σ _ hs]; simp
  | ask k ih =>
    intro σ o hs
    simp only [ProgF.sem, ProgF.run]
    rw [hp.1 σ ext hs]; exact ih _ (hp.2 ext) σ o hs
  | send s y e D k ih =>
    intro σ o hs
    simp only [ProgF.sem, ProgF.run]
    rw [hno y hp.1]
    exact ih D (hp.2 D) _ _ (fun b hb => by rw [h.other _ _ _ hb]; exact hs b hb)

/-! ### Theorems -/

/-- One step of the product = one step of the system. -/
theorem stepF_product (S : SysA Ev Env Out) (entry : Ev → Option Nat) (a b : Nat) (rest : List Nat)
    (hent : ∀ e r, entry e = some r → r ∈ S.ids)
    (hord : IsOrder S (a :: b :: rest)) (h1 : Req1 S (a :: b :: rest)) (h2 : Req2P S (a :: b :: rest))
    (hcb : NoCallback S a b) (h3 : Req3Ext S entry (a :: b :: rest))
    (depth : Nat) (hdepth : S.ids.length + 4 ≤ depth)
    (ext : Config) (s : (S.productF depth a b rest).State) (i : Input Ev Env) :
    let P := S.productF depth a b rest
    (P.view (P.step entry ext s i).1 ext, (P.step entry ext s i).2) =
      S.stepF entry depth i (P.view s ext) := by
  classical
  intro P
  have hP : GoodF S depth (a :: b :: rest) P := goodF_product S a b rest hord h1 h2 hcb depth hdepth
  cases he : entry i.event with
  | none => simp only [OpenF.step, Sys.stepF, he]
  | some r =>
    have hri := hent _ _ he
    have hd : (a :: b :: rest).length ≤ depth :=
      Nat.le_trans (length_le_of_nodup _ _ hord.1 (fun a ha => (hord.2 a).1 ha)) (by omega)
    have hr := runF_sem hP.view (S.del i.env depth) (fun y hy e p => by
      unfold Sys.del; rw [if_neg (fun h => hy ((hord.2 y).2 h))]) ext (P.react s r i) (hP.ok s r i)
      ext [] (fun _ _ => rfl)
    have hs := hP.sem s r i hri ext []
    simp only [OpenF.step, Sys.stepF, he]
    rw [stepF_eq hord h1 h2 depth hd i (h3 i.event (by rw [he]; simp)) r hri, ← hs, hr]
    simp

/-- MAIN THEOREM of stage 3. For every initial state `s` of the product and every finite word `w` the
product and the system give, step by step, the same states of all automata and the same
lists of outputs. -/
theorem product_equivF (S : SysA Ev Env Out) (entry : Ev → Option Nat) (a b : Nat) (rest : List Nat)
    (hent : ∀ e r, entry e = some r → r ∈ S.ids)
    (hord : IsOrder S (a :: b :: rest)) (h1 : Req1 S (a :: b :: rest)) (h2 : Req2P S (a :: b :: rest))
    (hcb : NoCallback S a b) (h3 : Req3Ext S entry (a :: b :: rest))
    (depth : Nat) (hdepth : S.ids.length + 4 ≤ depth)
    (ext : Config) (w : List (Input Ev Env)) (s : (S.productF depth a b rest).State) :
    let P := S.productF depth a b rest
    (P.run entry ext w s).map (fun r => (P.view r.1 ext, r.2)) =
      S.runF entry depth w (P.view s ext) := by
  intro P
  induction w generalizing s with
  | nil => rfl
  | cons i w ih =>
    have h := stepF_product S entry a b rest hent hord h1 h2 hcb h3 depth hdepth ext s i
    simp only [OpenF.run, Sys.runF, List.map_cons]
    rw [ih, ← h]

/-- The start state of the product is the combination of the start states. -/
theorem productF_start (S : SysA Ev Env Out) (depth a b : Nat) (rest : List Nat) :
    (S.productF depth a b rest).view (S.productF depth a b rest).start S.startConfig = S.startConfig := by
  have hu : ∀ x, upd S.startConfig x (S.aut x).start = S.startConfig := fun x => upd_self rfl
  have key : ∀ (todo : List Nat) (P : OpenF Ev Env Out), P.view P.start S.startConfig = S.startConfig →
      (todo.foldl (fun P x => P.mul x (S.aut x)) P).view
        (todo.foldl (fun P x => P.mul x (S.aut x)) P).start S.startConfig = S.startConfig := by
    intro todo
    induction todo with
    | nil => intro P h; exact h
    | cons x todo ih =>
      intro P h
      refine ih (P.mul x (S.aut x)) ?_
      show P.view P.start (upd S.startConfig x (S.aut x).start) = _
      rw [hu, h]
  refine key rest _ ?_
  show upd (upd S.startConfig a (S.aut a).start) b (S.aut b).start = _
  rw [hu, hu]

/-- The same from the start states. -/
theorem product_equivF_start (S : SysA Ev Env Out) (entry : Ev → Option Nat) (a b : Nat) (rest : List Nat)
    (hent : ∀ e r, entry e = some r → r ∈ S.ids)
    (hord : IsOrder S (a :: b :: rest)) (h1 : Req1 S (a :: b :: rest)) (h2 : Req2P S (a :: b :: rest))
    (hcb : NoCallback S a b) (h3 : Req3Ext S entry (a :: b :: rest))
    (depth : Nat) (hdepth : S.ids.length + 4 ≤ depth) (w : List (Input Ev Env)) :
    let P := S.productF depth a b rest
    (P.run entry S.startConfig w P.start).map (fun r => (P.view r.1 S.startConfig, r.2)) =
      S.runF entry depth w S.startConfig := by
  intro P
  have h := product_equivF S entry a b rest hent hord h1 h2 hcb h3 depth hdepth S.startConfig w P.start
  have hs := productF_start S depth a b rest
  simp only [P] at h ⊢
  rw [h, hs]

end Fsm
