/-
Executable checks of the hypotheses of `product_equivF` for systems with finitely many
events. If a check returns `true`, the hypothesis holds (proved here).
-/
import FsmProduct.FullMain
import FsmProduct.Check

namespace Fsm

variable {Ev Env Out : Type} [DecidableEq Ev]

/-- The list `evs` is enough for the checks: any event `e` works like the event `rep e` of the list (an
event which is not in the list can only fire transitions on "any other event"), and `rep e = e` for the
events that come from outside or are sent by somebody. Transitions exist only in the states of the table. -/
structure Covers (S : SysA Ev Env Out) (entry : Ev → Option Nat) (evs : List Ev) (rep : Ev → Ev) : Prop where
  states : ∀ a ∈ S.ids, ∀ s e, (S.aut a).trans s e ≠ [] → s < (S.aut a).states.length
  same   : ∀ a ∈ S.ids, ∀ s e, (S.aut a).trans s e = (S.aut a).trans s (rep e)
  mem    : ∀ e, rep e ∈ evs
  ext    : ∀ e, entry e ≠ none → rep e = e
  sent   : ∀ a ∈ S.ids, ∀ e x e', S.SendsOn a e x e' → rep e' = e'

/-- All (event, receiver, sent event) of automaton `a`. -/
def Sys.sendRows (S : SysA Ev Env Out) (evs : List Ev) (a : Nat) : List (Ev × Nat × Ev) :=
  (List.range (S.aut a).states.length).flatMap fun s => evs.flatMap fun e =>
    ((S.aut a).trans s e).flatMap fun t => t.outputs.filterMap fun
      | .out _     => none
      | .send x e' => some (e, x, e')

omit [DecidableEq Ev] in
theorem mem_sendRows {S : SysA Ev Env Out} {entry : Ev → Option Nat} {evs : List Ev} {rep : Ev → Ev}
    (hf : Covers S entry evs rep) {a x : Nat} {e e' : Ev}
    (ha : a ∈ S.ids) (h : S.SendsOn a e x e') : (rep e, x, e') ∈ S.sendRows evs a := by
  obtain ⟨s, t, ht, hx⟩ := h
  have h0 := hf.states a ha s e (List.ne_nil_of_mem ht)
  rw [hf.same a ha] at ht
  simp only [Sys.sendRows, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  exact ⟨s, h0, rep e, hf.mem e, t, ht, _, hx, rfl⟩

def Req2P.check (S : SysA Ev Env Out) (evs : List Ev) (ord : List Nat) : Bool :=
  S.ids.all fun a => (S.sendRows evs a).all fun r =>
    decide (r.2.1 ∉ S.ids) || (decide (a ≠ r.2.1) && decide (stepOf ord a ≤ stepOf ord r.2.1))

omit [DecidableEq Ev] in
theorem req2P_of_check {S : SysA Ev Env Out} {entry : Ev → Option Nat} {evs : List Ev} {rep : Ev → Ev}
    (hf : Covers S entry evs rep) {ord : List Nat}
    (h : Req2P.check S evs ord = true) : Req2P S ord := by
  intro a ha x hx hs
  obtain ⟨s, e, t, ht, e', hxt⟩ := hs
  simp only [Req2P.check, List.all_eq_true] at h
  have := h a ha _ (mem_sendRows hf ha ⟨s, t, ht, hxt⟩)
  simpa [hx] using this

/-- May `e` come to `x` by an event addressed inside the pair `x`, `y`? -/
def arrivesB (S : SysA Ev Env Out) (evs : List Ev) (x y : Nat) (e : Ev) : Bool :=
  (S.sendRows evs y).any (fun r => decide (r.2 = (x, e))) ||
    ((S.aut y).states.any (fun l => decide (x ∈ l)) &&
      (S.sendRows evs x).any (fun r => decide (r.2 = (y, e))))

def NoCallback.check (S : SysA Ev Env Out) (evs : List Ev) (a b : Nat) : Bool :=
  (S.sendRows evs a).all (fun r => decide (r.2.1 ≠ b) || !arrivesB S evs a b r.1) &&
  (S.sendRows evs b).all (fun r => decide (r.2.1 ≠ a) || !arrivesB S evs b a r.1)

theorem noCallback_of_check {S : SysA Ev Env Out} {entry : Ev → Option Nat} {evs : List Ev} {rep : Ev → Ev}
    (hf : Covers S entry evs rep) {a b : Nat}
    (ha : a ∈ S.ids) (hb : b ∈ S.ids) (h : NoCallback.check S evs a b = true) : NoCallback S a b := by
  have harr : ∀ {x y e}, x ∈ S.ids → y ∈ S.ids → Arrives S x y e → arrivesB S evs x y e = true := by
    intro x y e hx hy h
    simp only [arrivesB, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
    rcases h with ⟨e0, h⟩ | ⟨⟨s, hs⟩, e0, h⟩
    · exact Or.inl ⟨_, mem_sendRows hf hy h, rfl⟩
    · exact Or.inr ⟨⟨_, mem_states_of_nested hs, hs⟩, _, mem_sendRows hf hx h, rfl⟩
  have hrep : ∀ {x y e}, x ∈ S.ids → y ∈ S.ids → Arrives S x y e → rep e = e := by
    intro x y e hx hy h
    rcases h with ⟨e0, h⟩ | ⟨_, e0, h⟩
    · exact hf.sent y hy _ _ _ h
    · exact hf.sent x hx _ _ _ h
  simp only [NoCallback.check, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun e e' h1 h2 => ?_, fun e e' h1 h2 => ?_⟩
  · have := h.1 _ (mem_sendRows hf ha h2)
    simp [hrep ha hb h1, harr ha hb h1] at this
  · have := h.2 _ (mem_sendRows hf hb h2)
    simp [hrep hb ha h1, harr hb ha h1] at this

def reactsB (S : SysA Ev Env Out) (e : Ev) (a : Nat) : Bool :=
  (List.range (S.aut a).states.length).any fun s => !((S.aut a).trans s e).isEmpty

def Req3Ext.check (S : SysA Ev Env Out) (entry : Ev → Option Nat) (evs : List Ev) (ord : List Nat) : Bool :=
  evs.all fun e => (entry e).isNone || Req3On.check S ord (reactsB S e)

omit [DecidableEq Ev] in
theorem req3Ext_of_check {S : SysA Ev Env Out} {entry : Ev → Option Nat} {evs : List Ev} {rep : Ev → Ev}
    (hf : Covers S entry evs rep) {ord : List Nat} (h : Req3Ext.check S entry evs ord = true) :
    Req3Ext S entry ord := by
  intro e he p hp s x y hE hx hy u d hu hd hdu hRu hRd
  have hui := hu.ids hx
  have hdi := hd.toBelow.ids hy
  have hev : e ∈ evs := hf.ext e he ▸ hf.mem e
  simp only [Req3Ext.check, List.all_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
  have hc := (h e hev).resolve_left he
  refine req3On_of_check (R := fun a => a ∈ S.ids ∧ (S.aut a).ReactsOn e) (r := reactsB S e) ?_ hc p hp s x y hE
    hx hy u d hu hd hdu ⟨hui, hRu⟩ ⟨hdi, hRd⟩
  rintro a ⟨ha, s', hs'⟩
  simp only [reactsB, List.any_eq_true, List.mem_range]
  exact ⟨s', hf.states a ha s' e hs', by simpa using hs'⟩

/-- All hypotheses of the main theorem in one check. -/
def fullCheck (S : SysA Ev Env Out) (entry : Ev → Option Nat) (evs : List Ev) (a b : Nat)
    (rest : List Nat) : Bool :=
  let ord := a :: b :: rest
  IsOrder.check S ord && Req1.check S ord && Req2P.check S evs ord && NoCallback.check S evs a b &&
    Req3Ext.check S entry evs ord

/-- If the check is passed, the product and the system do the same on every word. -/
theorem equiv_of_fullCheck (S : SysA Ev Env Out) (entry : Ev → Option Nat) (evs : List Ev) (rep : Ev → Ev)
    (hf : Covers S entry evs rep) (hent : ∀ e r, entry e = some r → r ∈ S.ids) (a b : Nat) (rest : List Nat)
    (h : fullCheck S entry evs a b rest = true) (depth : Nat) (hdepth : S.ids.length + 4 ≤ depth)
    (w : List (Input Ev Env)) :
    let P := S.productF depth a b rest
    (P.run entry S.startConfig w P.start).map (fun r => (P.view r.1 S.startConfig, r.2)) =
      S.runF entry depth w S.startConfig := by
  simp only [fullCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have ho := isOrder_of_check h1
  exact product_equivF_start S entry a b rest hent ho (req1_of_check h2) (req2P_of_check hf h3)
    (noCallback_of_check hf ((ho.2 a).1 (by simp)) ((ho.2 b).1 (by simp)) h4) (req3Ext_of_check hf h5)
    depth hdepth w

end Fsm
