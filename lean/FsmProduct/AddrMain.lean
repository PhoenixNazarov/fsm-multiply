/-
Main theorem of stage 2: nested automata, guards, priorities, outputs AND addressed
events with delivery to the automata nested in the receiver.

* `join_sem`        : the program built by one multiplication means the same as the old program,
                      where a send to `x` is a real delivery to `x`;
* `product_equivA`  : requirements 1, 2, 3 and "below receivers the nesting is a tree" imply that the
                      product and the system give the same states and outputs on every finite word.
-/
import FsmProduct.AddrSystem

namespace Fsm

variable {Ev Env Out : Type}

/-! ### Meaning of a program inside the system -/

/-- What a program does with the states of all automata, when a send is a real delivery `del`.
The product writes its own states before every send and at the end. -/
def Prog.sem (F : Open Ev Env (Act Ev Out)) (del : Nat → Ev → World Out → World Out) :
    Prog Ev Out F.State → World Out → F.State × World Out
  | .ret s,        w => (s, (F.view s w.1, w.2))
  | .out z k,      w => Prog.sem F del k (w.1, w.2 ++ [z])
  | .ask k,        w => Prog.sem F del (k w.1) w
  | .send s y e k, w => Prog.sem F del k (del y e (F.view s w.1, w.2))

/-- A program of the product of `l` asks only about automata outside of `l` and sends
only to automata outside of `l`. -/
def Prog.Ok {St : Type} (l : List Nat) : Prog Ev Out St → Prop
  | .ret _        => True
  | .out _ k      => k.Ok l
  | .ask k        => (∀ σ σ' : Config, (∀ b, b ∉ l → σ b = σ' b) → k σ = k σ') ∧ ∀ σ, (k σ).Ok l
  | .send _ y _ k => y ∉ l ∧ k.Ok l

/-- The view: states of the members of `l` come from the product, the others from outside. -/
structure ViewOk (l : List Nat) (F : Open Ev Env (Act Ev Out)) : Prop where
  other : ∀ s ext b, b ∉ l → F.view s ext b = ext b
  own   : ∀ s ext ext' b, b ∈ l → F.view s ext b = F.view s ext' b

section
variable {l : List Nat} {F : Open Ev Env (Act Ev Out)}

theorem ViewOk.stale (h : ViewOk l F) (s : F.State) {σ σ' : Config}
    (hs : ∀ b, b ∉ l → σ b = σ' b) : F.view s σ = F.view s σ' := by
  funext b
  by_cases hb : b ∈ l
  · exact h.own _ _ _ _ hb
  · rw [h.other _ _ _ hb, h.other _ _ _ hb, hs b hb]

/-- If the members of `l` already have the states of the product, the view changes nothing. -/
theorem ViewOk.keep (h : ViewOk l F) (s : F.State) {σ σ' : Config}
    (hs : ∀ b ∈ l, σ' b = F.view s σ b) : F.view s σ' = σ' := by
  funext b
  by_cases hb : b ∈ l
  · rw [hs b hb]; exact h.own _ _ _ _ hb
  · exact h.other _ _ _ hb

theorem sem_stale (h : ViewOk l F) (del : Nat → Ev → World Out → World Out)
    (p : Prog Ev Out F.State) (hp : p.Ok l) : ∀ (σ σ' : Config) (o : List Out),
      (∀ b, b ∉ l → σ b = σ' b) → p.sem F del (σ, o) = p.sem F del (σ', o) := by
  induction p with
  | ret s => intro σ σ' o hs; simp only [Prog.sem]; rw [h.stale s hs]
  | out z k ih => intro σ σ' o hs; exact ih hp σ σ' _ hs
  | ask k ih => intro σ σ' o hs; simp only [Prog.sem]; rw [hp.1 σ σ' hs]; exact ih _ (hp.2 σ') σ σ' o hs
  | send s y e k ih => intro σ σ' o hs; simp only [Prog.sem]; rw [h.stale s hs]

theorem sem_view (h : ViewOk l F) (del : Nat → Ev → World Out → World Out)
    (p : Prog Ev Out F.State) : ∀ w, F.view (p.sem F del w).1 (p.sem F del w).2.1 = (p.sem F del w).2.1 := by
  induction p with
  | ret s => intro w; exact h.keep s (σ := w.1) (fun b _ => rfl)
  | out z k ih => intro w; exact ih _
  | ask k ih => intro w; exact ih _ _
  | send s y e k ih => intro w; exact ih _

theorem sem_acts (h : ViewOk l F) (del : Nat → Ev → World Out → World Out) (s : F.State)
    (k : Prog Ev Out F.State) (hk : k.Ok l) (as : List (Act Ev Out))
    (hfar : ∀ y e', Act.send y e' ∈ as → ∀ e w, ∀ b ∈ l, (del y e w).1 b = w.1 b) :
    ∀ (σ : Config) (o : List Out),
      (Prog.acts s as k).sem F del (σ, o) = k.sem F del (as.foldl (act del) (F.view s σ, o)) := by
  induction as with
  | nil =>
    intro σ o
    exact sem_stale h del k hk _ _ o (fun b hb => (h.other s σ b hb).symm)
  | cons a as ih =>
    intro σ o
    have ih := ih (fun y e' hy => hfar y e' (List.mem_cons_of_mem _ hy))
    cases a with
    | out z => exact ih σ _
    | send y e =>
      simp only [Prog.acts, Prog.sem, List.foldl_cons, act]
      generalize hw : del y e (F.view s σ, o) = w
      have hv : F.view s w.1 = w.1 := h.keep s (σ := σ) (fun b hb => by
        rw [← hw]; exact hfar y e (List.mem_cons_self ..) e _ b hb)
      have := ih w.1 w.2
      rw [hv] at this
      exact this

theorem acts_ok {St : Type} (s : St) (k : Prog Ev Out St) (hk : k.Ok l) (as : List (Act Ev Out))
    (h : ∀ y e', Act.send y e' ∈ as → y ∉ l) : (Prog.acts s as k).Ok l := by
  induction as with
  | nil => exact hk
  | cons a as ih =>
    have ih := ih (fun y e' hy => h y e' (List.mem_cons_of_mem _ hy))
    cases a with
    | out z => exact ih
    | send y e => exact ⟨h y e (List.mem_cons_self ..), ih⟩

end

/-! ### One multiplication -/

/-- What is needed about the new automaton `x` when it is multiplied into the product of `l`. -/
structure NewOk (S : SysA Ev Env Out) (l : List Nat) (x : Nat) (env : Env)
    (del : Nat → Ev → World Out → World Out) : Prop where
  fresh  : x ∉ l
  /-- a delivery to an automaton outside does not change the members of the product -/
  far    : ∀ y, y ∉ l ++ [x] → ∀ e w, ∀ b ∈ l ++ [x], (del y e w).1 b = w.1 b
  /-- delivery to `x`: it reacts, then the automata nested in its old state get the event -/
  unfold_ : ∀ e w, del x e w =
    ((S.aut x).nested (w.1 x)).foldl (fun w c => del c e w) (S.exec env del x e w)
  sends  : ∀ y, S.Sends x y → y ∉ l ++ [x]
  nested : ∀ s, ∀ c ∈ (S.aut x).nested s, c ∉ l ++ [x]

section
variable {S : SysA Ev Env Out} {l : List Nat} {P : OpenA Ev Env Out} {x : Nat} {env : Env}
  {del : Nat → Ev → World Out → World Out}

theorem viewOk_mul (hV : ViewOk l P.frame) (hx : x ∉ l) (m : AutA Ev Env Out) :
    ViewOk (l ++ [x]) (P.frame.mul x m) where
  other := fun s ext b hb => by
    simp only [List.mem_append, List.mem_singleton, not_or] at hb
    show P.frame.view s.1 (upd ext x s.2) b = ext b
    rw [hV.other _ _ _ hb.1, upd_other _ _ hb.2]
  own := fun s ext ext' b hb => by
    show P.frame.view s.1 (upd ext x s.2) b = P.frame.view s.1 (upd ext' x s.2) b
    rcases List.mem_append.1 hb with hb | hb
    · exact hV.own _ _ _ _ hb
    · rw [List.mem_singleton.1 hb, hV.other _ _ _ hx, hV.other _ _ _ hx, upd_same, upd_same]

theorem view_upd (hV : ViewOk l P.frame) (hx : x ∉ l) (p : P.frame.State) (σ : Config) (q q' : Nat) :
    P.frame.view p (upd σ x q') = upd (P.frame.view p (upd σ x q)) x q' := by
  funext b
  by_cases hbx : b = x
  · rw [hbx, upd_same, hV.other _ _ _ hx, upd_same]
  · rw [upd_other _ _ hbx]
    by_cases hb : b ∈ l
    · exact hV.own _ _ _ _ hb
    · rw [hV.other _ _ _ hb, hV.other _ _ _ hb, upd_other _ _ hbx, upd_other _ _ hbx]

theorem reactNew_ok (hV : ViewOk l P.frame) (hN : NewOk S l x env del) (i : Input Ev Env)
    (p : P.frame.State) (q : Nat) (k : Nat → Prog Ev Out (P.frame.State × Nat))
    (hk : ∀ q', (k q').Ok (l ++ [x])) : (P.reactNew x (S.aut x) i p q k).Ok (l ++ [x]) := by
  refine ⟨fun σ σ' h => ?_, fun σ => ?_⟩
  · have : P.frame.view p (upd σ x q) = P.frame.view p (upd σ' x q) := by
      refine hV.stale p (fun b hb => ?_)
      by_cases hbx : b = x
      · rw [hbx, upd_same, upd_same]
      · rw [upd_other _ _ hbx, upd_other _ _ hbx]; exact h b (by simp [hb, hbx])
    simp only [this]
  · dsimp only
    split
    · exact hk q
    · next t ht => exact acts_ok _ _ (hk _) _ (fun y e' hy => hN.sends y (sends_of_find ht hy))

theorem reactNew_sem (hV : ViewOk l P.frame) (hN : NewOk S l x env del) (e : Ev)
    (p : P.frame.State) (q : Nat) (k : Nat → Prog Ev Out (P.frame.State × Nat))
    (hk : ∀ q', (k q').Ok (l ++ [x])) (σ : Config) (o : List Out) :
    (P.reactNew x (S.aut x) ⟨e, env⟩ p q k).sem (P.frame.mul x (S.aut x)) del (σ, o) =
      let w := S.exec env del x e (P.frame.view p (upd σ x q), o)
      (k (w.1 x)).sem (P.frame.mul x (S.aut x)) del w := by
  have hV' := viewOk_mul hV hN.fresh (S.aut x)
  have hq : P.frame.view p (upd σ x q) x = q := by rw [hV.other _ _ _ hN.fresh, upd_same]
  simp only [OpenA.reactNew, Prog.sem, Sys.exec, hq]
  split
  · next h => 
    simp only [hq]
    refine sem_stale hV' del _ (hk q) _ _ o (fun b hb => ?_)
    exact (hV'.other (p, q) σ b hb).symm
  · next t ht =>
    have hs : ∀ y e', Act.send y e' ∈ t.outputs → y ∉ l ++ [x] :=
      fun y e' hy => hN.sends y (sends_of_find ht hy)
    have hx' : (t.outputs.foldl (act del) (upd (P.frame.view p (upd σ x q)) x t.target, o)).1 x =
        t.target := by
      rw [foldl_keep x _ (fun c hc w => ?_)]
      · exact upd_same _ _ _
      · cases c with
        | out z => rfl
        | send y e' => exact hN.far y (hs y e' hc) e' w x (by simp)
    rw [sem_acts hV' del (p, t.target) _ (hk _) t.outputs
      (fun y e' hy e w b hb => hN.far y (hs y e' hy) e w b hb) σ o, hx']
    rw [show (P.frame.mul x (S.aut x)).view (p, t.target) σ =
      upd (P.frame.view p (upd σ x q)) x t.target from view_upd hV hN.fresh p σ q t.target]

theorem join_ok (hV : ViewOk l P.frame) (hN : NewOk S l x env del) (p : Prog Ev Out P.frame.State)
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
  | send s y e k ih =>
    intro q
    simp only [OpenA.join]
    split
    · refine reactNew_ok hV hN _ s q _ (fun q' => acts_ok _ _ (ih hp.2 q') _ (fun y e' hy => ?_))
      simp only [List.mem_map, Act.send.injEq] at hy
      obtain ⟨c, hc, rfl, _⟩ := hy
      exact hN.nested q c hc
    · next hyx => exact ⟨by simp [hp.1, hyx], ih hp.2 q⟩

/-- The program built by one multiplication does the same as the old one, where a send to `x` is a
real delivery to `x`. -/
theorem join_sem (hV : ViewOk l P.frame) (hN : NewOk S l x env del)
    (p : Prog Ev Out P.frame.State) (hp : p.Ok l) : ∀ (q : Nat) (σ : Config) (o : List Out),
      (P.join x (S.aut x) env p q).sem (P.frame.mul x (S.aut x)) del (σ, o) =
        let r := p.sem P.frame del (upd σ x q, o)
        ((r.1, r.2.1 x), r.2) := by
  have hxv : ∀ (s : P.frame.State) (σ : Config) (q : Nat), P.frame.view s (upd σ x q) x = q :=
    fun s σ q => by rw [hV.other _ _ _ hN.fresh, upd_same]
  have hback : ∀ (σ : Config) (q : Nat), σ x = q → upd σ x q = σ := by
    intro σ q h; funext b; unfold upd; split
    · next hb => rw [hb, h]
    · rfl
  induction p with
  | ret s =>
    intro q σ o
    simp only [OpenA.join, Prog.sem]
    rw [hxv]; rfl
  | out z k ih => intro q σ o; exact ih hp q σ _
  | ask k ih => intro q σ o; exact ih _ (hp.2 _) q σ o
  | send s y e k ih =>
    intro q σ o
    simp only [OpenA.join]
    by_cases hyx : y = x
    · subst hyx
      rw [if_pos rfl]
      have hok : ∀ q', (Prog.acts (Out := Out) (s, q')
          (((S.aut y).nested q).map (fun c => Act.send c e))
          (P.join y (S.aut y) env k q')).Ok (l ++ [y]) := by
        intro q'
        refine acts_ok _ _ (join_ok hV hN k hp.2 q') _ (fun c e' hc => ?_)
        simp only [List.mem_map, Act.send.injEq] at hc
        obtain ⟨c, hc, rfl, _⟩ := hc
        exact hN.nested q c hc
      rw [reactNew_sem hV hN e s q _ hok σ o]
      simp only [Prog.sem]
      have hq : (P.frame.view s (upd σ y q), o).1 y = q := hxv s σ q
      rw [hN.unfold_ e, hq]
      have hkeepl : ∀ b ∈ l, (S.exec env del y e (P.frame.view s (upd σ y q), o)).1 b =
          P.frame.view s (upd σ y q) b := by
        intro b hb
        refine exec_keep S env (by intro h; exact hN.fresh (h ▸ hb)) (fun c hc e w => ?_) e _
        exact hN.far c (hN.sends c hc) e w b (by simp [hb])
      generalize S.exec env del y e (P.frame.view s (upd σ y q), o) = w at hkeepl ⊢
      have hV' := viewOk_mul hV hN.fresh (S.aut y)
      rw [sem_acts hV' del (s, w.1 y) _ (join_ok hV hN k hp.2 _) _ (fun c e' hc e w b hb => by
        simp only [List.mem_map, Act.send.injEq] at hc
        obtain ⟨c, hc, rfl, _⟩ := hc
        exact hN.far _ (hN.nested q _ hc) e w b hb) w.1 w.2]
      have hview : (P.frame.mul y (S.aut y)).view (s, w.1 y) w.1 = w.1 := by
        show P.frame.view s (upd w.1 y (w.1 y)) = w.1
        rw [hback _ _ rfl]
        exact hV.keep s (σ := upd σ y q) hkeepl
      rw [hview, List.foldl_map]
      have hxx : (((S.aut y).nested q).foldl (fun w c => act del w (Act.send c e)) (w.1, w.2)).1 y =
          w.1 y := foldl_keep y _ (fun c hc w => hN.far c (hN.nested q c hc) e w y (by simp)) _
      have hfold : ((S.aut y).nested q).foldl (fun w c => act del w (Act.send c e)) (w.1, w.2) =
          ((S.aut y).nested q).foldl (fun w c => del c e w) w := rfl
      rw [hfold] at hxx ⊢
      generalize ((S.aut y).nested q).foldl (fun w c => del c e w) w = v at hxx ⊢
      have := ih hp.2 (w.1 y) v.1 v.2
      rw [hback _ _ hxx] at this
      exact this
    · rw [if_neg hyx]
      simp only [Prog.sem]
      have hyl : y ∉ l ++ [x] := by simp [hp.1, hyx]
      have hview : (P.frame.mul x (S.aut x)).view (s, q) σ = P.frame.view s (upd σ x q) := rfl
      rw [hview]
      have hxx := hN.far y hyl e (P.frame.view s (upd σ x q), o) x (by simp)
      rw [show (P.frame.view s (upd σ x q), o).1 x = q from hxv s σ q] at hxx
      generalize del y e (P.frame.view s (upd σ x q), o) = v at hxx ⊢
      have := ih hp.2 q v.1 v.2
      rw [hback _ _ hxx] at this
      exact this

end

/-! ### The chain of products -/

open Classical in
/-- What is known about the product of the automata of `l`. -/
structure GoodA (S : SysA Ev Env Out) (depth : Nat) (l : List Nat) (P : OpenA Ev Env Out) : Prop where
  frame : Good S l P.frame
  ok    : ∀ s i, (P.react s i).Ok l
  sem   : ∀ s i σ o, ((P.react s i).sem P.frame (S.send0 i.env depth) (σ, o)).2 =
    S.execAll depth i (l.reverse.filter (fun a => decide (Active S (P.frame.view s σ) a)))
      (P.frame.view s σ, o)

theorem Good.viewOk {S : SysA Ev Env Out} {l : List Nat} {F : Open Ev Env (Act Ev Out)}
    (h : Good S l F) : ViewOk l F := ⟨h.other, h.own⟩

theorem goodA_single (S : SysA Ev Env Out) (depth : Nat)
    (hs : ∀ y, S.Sends S.root y → y ≠ S.root)
    (hfar : ∀ env y, y ≠ S.root → ∀ e w, (S.send0 env depth y e w).1 S.root = w.1 S.root) :
    GoodA S depth [S.root] (OpenA.single S.root (S.aut S.root)) := by
  have hF : Good S [S.root] (Open.single S.root (S.aut S.root)) := good_single S
  refine ⟨hF, ?_, ?_⟩
  · intro s i
    refine ⟨fun σ σ' h => ?_, fun σ => ?_⟩
    · have : upd σ S.root s = upd σ' S.root s := by
        funext b
        by_cases hb : b = S.root
        · rw [hb, upd_same, upd_same]
        · rw [upd_other _ _ hb, upd_other _ _ hb]; exact h b (by simp [hb])
      simp only [this]
    · dsimp only
      split
      · exact trivial
      · next t ht =>
        exact acts_ok _ _ (show Prog.Ok _ (Prog.ret _) from trivial) _ (fun y e' hy => by simpa using hs y (sends_of_find ht hy))
  · intro s i σ o
    have ha : Active S (upd σ S.root s) S.root := Active.root
    have hf : [S.root].reverse.filter
        (fun a => @decide (Active S (upd σ S.root s) a) (Classical.propDecidable _)) = [S.root] := by
      simp [ha]
    refine Eq.trans ?_ (congrArg (fun l => S.execAll depth i l (upd σ S.root s, o)) hf.symm)
    show _ = S.exec i.env (S.send0 i.env depth) S.root i.event (upd σ S.root s, o)
    simp only [OpenA.single, Prog.sem, Sys.exec, upd_same]
    split
    · next h => rw [show (⟨i.event, i.env⟩ : Input Ev Env) = i from rfl, h]; rfl
    · next t ht =>
      rw [show (⟨i.event, i.env⟩ : Input Ev Env) = i from rfl, ht]
      dsimp only
      rw [sem_acts hF.viewOk _ t.target (.ret t.target) trivial t.outputs (fun y e' hy e w b hb => by
        rw [List.mem_singleton.1 hb]
        exact hfar i.env y (hs y (sends_of_find ht hy)) e w) σ o]
      have hu : upd (upd σ S.root s) S.root t.target = upd σ S.root t.target := by
        funext b; unfold upd; split <;> rfl
      have hk : ∀ b ∈ [S.root], (t.outputs.foldl (act (S.send0 i.env depth))
          (upd σ S.root t.target, o)).1 b = upd σ S.root t.target b := by
        intro b hb
        refine foldl_keep b _ (fun c hc w => ?_) _
        cases c with
        | out z => rfl
        | send y e' =>
          rw [List.mem_singleton.1 hb]
          exact hfar i.env y (hs y (sends_of_find ht hc)) e' w
      have hv := hF.viewOk.keep t.target (σ := σ) hk
      rw [hu]
      show ((Open.single S.root (S.aut S.root)).view t.target _, _) = _
      rw [show (Open.single S.root (S.aut S.root)).view t.target σ = upd σ S.root t.target from rfl, hv]

theorem goodA_mul {S : SysA Ev Env Out} {depth : Nat} {l : List Nat} {P : OpenA Ev Env Out}
    (hP : GoodA S depth l P) (hroot : S.root ∈ S.ids) (hrl : S.root ∈ l) {x : Nat}
    (hx : x ∉ l) (hxi : x ∈ S.ids) (hl : Closed S l)
    (hxp : ∀ p ∈ S.ids, ∀ s, x ∈ (S.aut p).nested s → p ∈ l)
    (hN : ∀ env, NewOk S l x env (S.send0 env depth)) :
    GoodA S depth (l ++ [x]) (P.mul x (S.aut x)) := by
  classical
  have hV := hP.frame.viewOk
  have hF := good_mul hP.frame hroot hrl hx hxi hl hxp
  have hact : ∀ (p : P.frame.State) (ext : Config),
      x ∈ P.frame.nested p ↔ Active S (P.frame.view p ext) x := by
    intro p ext
    rw [hP.frame.nested p ext x hx]
    constructor
    · rintro ⟨z, _, ha, hn⟩; exact Active.nested ha (mem_nest.2 ⟨hn, hxi⟩)
    · intro ha
      cases ha with
      | root => exact absurd hrl hx
      | @nested p' _ hp hc =>
        exact ⟨p', hxp p' (hp.mem_ids hroot) _ (mem_nest.1 hc).1, hp, (mem_nest.1 hc).1⟩
  refine ⟨hF, ?_, ?_⟩
  · intro s i
    show (if _ then _ else _ : Prog Ev Out (P.frame.State × Nat)).Ok _
    split
    · exact reactNew_ok hV (hN i.env) i _ _ _ (fun q' => join_ok hV (hN i.env) _ (hP.ok _ _) q')
    · exact join_ok hV (hN i.env) _ (hP.ok _ _) _
  · intro s i σ o
    show (Prog.sem (P.frame.mul x (S.aut x)) (S.send0 i.env depth) (if _ then _ else _) (σ, o)).2 =
      S.execAll depth i ((l ++ [x]).reverse.filter
        (fun a => decide (Active S (P.frame.view s.1 (upd σ x s.2)) a)))
        (P.frame.view s.1 (upd σ x s.2), o)
    rw [show (l ++ [x]).reverse = x :: l.reverse by simp, List.filter_cons]
    by_cases hc : x ∈ P.frame.nested s.1
    · have ha := (hact s.1 (upd σ x s.2)).1 hc
      simp only [hc, if_true, ha, decide_true]
      rw [reactNew_sem hV (hN i.env) i.event s.1 s.2 _
        (fun q' => join_ok hV (hN i.env) _ (hP.ok _ _) q') σ o]
      have hkeep : ∀ b ∈ l, (S.exec i.env (S.send0 i.env depth) x i.event
          (P.frame.view s.1 (upd σ x s.2), o)).1 b = P.frame.view s.1 (upd σ x s.2) b := by
        intro b hb
        refine exec_keep S i.env (by intro h; exact hx (h ▸ hb)) (fun c hc e w => ?_) _ _
        exact (hN i.env).far c ((hN i.env).sends c hc) e w b (by simp [hb])
      show _ = S.execAll depth i _ (S.exec i.env (S.send0 i.env depth) x i.event
          (P.frame.view s.1 (upd σ x s.2), o))
      generalize S.exec i.env (S.send0 i.env depth) x i.event
          (P.frame.view s.1 (upd σ x s.2), o) = w at hkeep ⊢
      have hjs := join_sem hV (hN i.env) (P.react s.1 i) (hP.ok _ _) (w.1 x) w.1 w.2
      have hu : upd w.1 x (w.1 x) = w.1 := by
        funext b; unfold upd; split
        · next hb => rw [hb]
        · rfl
      rw [hu] at hjs
      have hs := hP.sem s.1 i w.1 w.2
      rw [hV.keep s.1 (σ := upd σ x s.2) hkeep] at hs
      have hf : l.reverse.filter (fun a => decide (Active S (P.frame.view s.1 (upd σ x s.2)) a)) =
          l.reverse.filter (fun a => decide (Active S w.1 a)) := by
        refine List.filter_congr (fun a ha => ?_)
        have hal := List.mem_reverse.1 ha
        rw [decide_eq_decide]
        exact ⟨active_congr hroot hl (fun b hb => (hkeep b hb).symm) hal,
          active_congr hroot hl hkeep hal⟩
      rw [hf]
      show (Prog.sem _ _ _ (w.1, w.2)).2 = _
      rw [hjs]
      exact hs
    · have ha : ¬ Active S (P.frame.view s.1 (upd σ x s.2)) x := fun h => hc ((hact _ _).2 h)
      simp only [hc, if_false, ha, decide_false, Bool.false_eq_true]
      rw [join_sem hV (hN i.env) (P.react s.1 i) (hP.ok _ _) s.2 σ o]
      exact hP.sem s.1 i (upd σ x s.2) o

theorem frame_product (S : SysA Ev Env Out) (a : Nat) (rest : List Nat) :
    (S.productA a rest).frame = S.product a rest := by
  have key : ∀ (todo : List Nat) (P : OpenA Ev Env Out),
      (todo.foldl (fun P x => P.mul x (S.aut x)) P).frame =
        todo.foldl (fun P x => P.mul x (S.aut x)) P.frame := by
    intro todo
    induction todo with
    | nil => intro P; rfl
    | cons x todo ih => intro P; exact ih _
  exact key rest _

/-- Unknown automata may be left out of a list of deliveries. -/
theorem foldl_known (S : SysA Ev Env Out) (env : Env) (f : Nat) (e : Ev) (l : List Nat)
    (w : World Out) :
    (l.filter (fun b => decide (b ∈ S.ids))).foldl (fun w c => S.send0 env f c e w) w =
      l.foldl (fun w c => S.send0 env f c e w) w := by
  induction l generalizing w with
  | nil => rfl
  | cons c l ih =>
    by_cases hc : c ∈ S.ids
    · rw [List.filter_cons_of_pos (by simpa using hc)]; exact ih _
    · rw [List.filter_cons_of_neg (by simpa using hc), ih, List.foldl_cons]
      congr 1
      unfold Sys.send0; rw [if_neg hc]

/-- The chain of products has the facts for all automata of the order. -/
theorem goodA_product (S : SysA Ev Env Out) (rest : List Nat)
    (hord : IsOrder S (S.root :: rest)) (h1 : Req1 S (S.root :: rest)) (h2 : Req2 S (S.root :: rest))
    (depth : Nat) (hdepth : (S.root :: rest).length ≤ depth) :
    GoodA S depth (S.root :: rest) (S.productA S.root rest) := by
  have hroot : S.root ∈ S.ids := (hord.2 _).1 (List.mem_cons_self ..)
  -- members of a first part of the order stand before all the others
  have pre : ∀ (l todo : List Nat), S.root :: rest = l ++ todo → ∀ b ∈ l, ∀ y, y ∉ l →
      Before (S.root :: rest) b y := by
    intro l todo he b hb y hy
    unfold Before
    rw [he, List.idxOf_append, List.idxOf_append, if_pos hb, if_neg hy]
    have := List.idxOf_lt_length_of_mem hb
    omega
  have hfar : ∀ (l todo : List Nat), S.root :: rest = l ++ todo → ∀ env y, y ∉ l → ∀ e w, ∀ b ∈ l,
      (S.send0 env depth y e w).1 b = w.1 b :=
    fun l todo he env y hy e w b hb => send0_keep h1 h2 env depth (pre l todo he b hb y hy) e w
  have hback : ∀ (l todo : List Nat), S.root :: rest = l ++ todo → ∀ a y, (y ∈ S.ids →
      Before (S.root :: rest) a y) → (∀ b ∈ l, b = a ∨ Before (S.root :: rest) b a) → y ∉ l := by
    intro l todo he a y hay hl hy
    have hyi : y ∈ S.ids := (hord.2 y).1 (by rw [he]; simp [hy])
    have h := hay hyi
    rcases hl y hy with h' | h'
    · rw [h'] at h; exact Nat.lt_irrefl _ h
    · exact Nat.lt_irrefl _ (Nat.lt_trans h h')
  have key : ∀ (todo l : List Nat) (P : OpenA Ev Env Out), GoodA S depth l P → S.root ∈ l →
      S.root :: rest = l ++ todo →
      GoodA S depth (S.root :: rest) (todo.foldl (fun P x => P.mul x (S.aut x)) P) := by
    intro todo
    induction todo with
    | nil => intro l P hP _ he; rw [he, List.append_nil]; exact hP
    | cons x todo ih =>
      intro l P hP hrl he
      have hnd : (l ++ x :: todo).Nodup := he ▸ hord.1
      have hxl : x ∉ l := fun h =>
        (List.pairwise_append.1 hnd).2.2 x h x (List.mem_cons_self ..) rfl
      have hxi : x ∈ S.ids := (hord.2 x).1 (by rw [he]; simp)
      have he' : S.root :: rest = (l ++ [x]) ++ todo := by simp [he]
      have hlast : ∀ b ∈ l ++ [x], b = x ∨ Before (S.root :: rest) b x := by
        intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact Or.inr (pre l (x :: todo) he b hb x hxl)
        · exact Or.inl (List.mem_singleton.1 hb)
      have hcl : ∀ p c, Before (S.root :: rest) p c → (c ∈ l ∨ c = x) → p ∈ l := by
        intro p c hb hc
        apply Classical.byContradiction
        intro hp
        rcases hc with hc | hc
        · exact Nat.lt_irrefl _ (Nat.lt_trans hb (pre l _ he c hc p hp))
        · subst hc
          by_cases hpc : p = c
          · rw [hpc] at hb; exact Nat.lt_irrefl _ hb
          · exact Nat.lt_irrefl _ (Nat.lt_trans hb
              (pre (l ++ [c]) todo he' c (by simp) p (by simp [hp, hpc])))
      refine ih (l ++ [x]) (P.mul x (S.aut x))
        (goodA_mul hP hroot hrl hxl hxi ?_ ?_ (fun env => ?_)) (by simp [hrl]) he'
      · exact fun p hp s c hc hci hcl' => hcl p c (h1 p hp s c hc hci) (Or.inl hcl')
      · exact fun p hp s hc => hcl p x (h1 p hp s x hc hxi) (Or.inr rfl)
      · refine ⟨hxl, hfar (l ++ [x]) todo he' env, fun e w => ?_, fun y hy => ?_, fun s c hc => ?_⟩
        · rw [send0_unfold hord h1 h2 env depth hdepth e w x hxi]
          exact foldl_known S env depth e _ _
        · exact hback _ _ he' x y (fun hyi => h2 x hxi y hyi hy) hlast
        · exact hback _ _ he' x c (fun hci => h1 x hxi s c hc hci) hlast
  have he : S.root :: rest = [S.root] ++ rest := rfl
  refine key rest [S.root] _ (goodA_single S depth (fun y hy => ?_) (fun env y hy e w => ?_))
    (by simp) he
  · have := hback [S.root] rest he S.root y (fun hyi => h2 _ hroot y hyi hy) (by simp)
    simpa using this
  · exact hfar [S.root] rest he env y (by simpa using hy) e w S.root (by simp)

/-- When all automata are in the product, a program can be run alone. -/
theorem run_sem {l : List Nat} {F : Open Ev Env (Act Ev Out)} (h : ViewOk l F)
    (del : Nat → Ev → World Out → World Out) (hno : ∀ y, y ∉ l → ∀ e w, del y e w = w) (ext : Config)
    (p : Prog Ev Out F.State) (hp : p.Ok l) : ∀ (σ : Config) (o : List Out), (∀ b, b ∉ l → σ b = ext b) →
      p.sem F del (σ, o) = ((p.run ext).1, (F.view (p.run ext).1 ext, o ++ (p.run ext).2)) := by
  induction p with
  | ret s => intro σ o hs; simp only [Prog.sem, Prog.run, List.append_nil]; rw [h.stale s hs]
  | out z k ih =>
    intro σ o hs
    simp only [Prog.sem, Prog.run]
    rw [ih hp σ _ hs]; simp
  | ask k ih =>
    intro σ o hs
    simp only [Prog.sem, Prog.run]
    rw [hp.1 σ ext hs]; exact ih _ (hp.2 ext) σ o hs
  | send s y e k ih =>
    intro σ o hs
    simp only [Prog.sem, Prog.run]
    rw [hno y hp.1]
    exact ih hp.2 _ _ (fun b hb => by rw [h.other _ _ _ hb]; exact hs b hb)

/-! ### Theorems -/

/-- One step of the product = one step of the system. -/
theorem stepA_product (S : SysA Ev Env Out) (rest : List Nat)
    (hord : IsOrder S (S.root :: rest)) (h1 : Req1 S (S.root :: rest)) (h2 : Req2 S (S.root :: rest))
    (h3 : Req3 S (S.root :: rest)) (ht : ReceiverTree S)
    (depth : Nat) (hdepth : S.ids.length ≤ depth)
    (ext : Config) (s : (S.productA S.root rest).frame.State) (i : Input Ev Env) :
    let P := S.productA S.root rest
    (P.frame.view (P.step ext s i).1 ext, (P.step ext s i).2) =
      S.stepA depth i (P.frame.view s ext) := by
  classical
  intro P
  have hroot : S.root ∈ S.ids := (hord.2 _).1 (List.mem_cons_self ..)
  have hd : (S.root :: rest).length ≤ depth :=
    Nat.le_trans (length_le_of_nodup _ _ hord.1 (fun a ha => (hord.2 a).1 ha)) hdepth
  have hP : GoodA S depth (S.root :: rest) P := goodA_product S rest hord h1 h2 depth hd
  have hV := hP.frame.viewOk
  have hr := run_sem hV (S.send0 i.env depth) (fun y hy e w => by
    unfold Sys.send0; rw [if_neg (fun h => hy ((hord.2 y).2 h))]) ext (P.react s i) (hP.ok s i)
    ext [] (fun _ _ => rfl)
  have hs := hP.sem s i ext []
  rw [stepA_eq hord hroot h1 h2 h3 ht depth hd i, ← hs, hr]
  rfl

/-- MAIN THEOREM of stage 2. The multiplication order starts with the root, lists every
automaton once and satisfies requirements 1, 2 and 3; below the receivers of addressed events the
nesting is a tree. Then for every initial state `s` of the product and every finite word `w`
the product and the system give, step by step, the same states of all automata and the
same lists of outputs. -/
theorem product_equivA (S : SysA Ev Env Out) (rest : List Nat)
    (hord : IsOrder S (S.root :: rest)) (h1 : Req1 S (S.root :: rest)) (h2 : Req2 S (S.root :: rest))
    (h3 : Req3 S (S.root :: rest)) (ht : ReceiverTree S)
    (depth : Nat) (hdepth : S.ids.length ≤ depth)
    (ext : Config) (w : List (Input Ev Env)) (s : (S.productA S.root rest).frame.State) :
    let P := S.productA S.root rest
    (P.run ext w s).map (fun r => (P.frame.view r.1 ext, r.2)) =
      S.runA depth w (P.frame.view s ext) := by
  intro P
  induction w generalizing s with
  | nil => rfl
  | cons i w ih =>
    have h := stepA_product S rest hord h1 h2 h3 ht depth hdepth ext s i
    simp only [OpenA.run, Sys.runA, List.map_cons]
    rw [ih, ← h]

/-- The same from the start states. -/
theorem product_equivA_start (S : SysA Ev Env Out) (rest : List Nat)
    (hord : IsOrder S (S.root :: rest)) (h1 : Req1 S (S.root :: rest)) (h2 : Req2 S (S.root :: rest))
    (h3 : Req3 S (S.root :: rest)) (ht : ReceiverTree S)
    (depth : Nat) (hdepth : S.ids.length ≤ depth) (w : List (Input Ev Env)) :
    let P := S.productA S.root rest
    (P.run S.startConfig w P.frame.start).map (fun r => (P.frame.view r.1 S.startConfig, r.2)) =
      S.runA depth w S.startConfig := by
  intro P
  have h : P.frame.view P.frame.start S.startConfig = S.startConfig := by
    have hf : P.frame = S.product S.root rest := frame_product S S.root rest
    rw [hf]
    funext a; rw [product_start S rest hord.1]; split <;> rfl
  have := product_equivA S rest hord h1 h2 h3 ht depth hdepth S.startConfig w P.frame.start
  simp only [P] at h this ⊢
  rw [this, h]

end Fsm
