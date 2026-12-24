/-
Facts about the SYSTEM of stage 3 (no products here).

* `ranked_of_noCallback` : without callbacks in the first pair every chain of events is short;
* `del_unfold`           : then the bound of depth is not important, one delivery can be unfolded;
* `stepF_eq`             : one step of the system that begins at `r` = the automata active from `r` BEFORE the
                           step react one after another in the multiplication order read backwards.
-/
import FsmProduct.FullBasic

namespace Fsm

variable {Ev Env Out : Type}

/-! ### Deliveries -/

theorem idxOf_inj {a b : Nat} : ∀ {l : List Nat}, a ∈ l → l.idxOf a = l.idxOf b → a = b
  | [], h, _ => by simp at h
  | c :: l, h, he => by
    rw [List.idxOf_cons, List.idxOf_cons] at he
    cases hca : c == a <;> cases hcb : c == b <;> simp only [hca, hcb, cond_true, cond_false] at he
    · rcases List.mem_cons.1 h with h | h
      · exact absurd hca (by simp [h])
      · exact idxOf_inj h (Nat.succ.inj he)
    · omega
    · omega
    · rw [← eq_of_beq hca, ← eq_of_beq hcb]

/-- Deliveries do not depend on where the external event goes. -/
theorem deliver_at (S : SysA Ev Env Out) (r : Nat) (env : Env) (f : Nat) :
    (S.at r).deliver env f = S.deliver env f := by
  induction f with
  | zero => rfl
  | succ f ih =>
    funext e p x
    rw [deliver_succ, deliver_succ, ih]
    have : (S.at r).sendA env f = S.sendA env f := by
      funext y e w; unfold Sys.sendA; rw [ih]; rfl
    rw [this]; rfl

theorem sendA_at (S : SysA Ev Env Out) (r : Nat) (env : Env) (f : Nat) :
    (S.at r).sendA env f = S.sendA env f := by
  funext y e w; unfold Sys.sendA; rw [deliver_at]; rfl

theorem Sys.SendsOn.sends {S : SysA Ev Env Out} {a x : Nat} {e e' : Ev} (h : S.SendsOn a e x e') :
    S.Sends a x := by
  obtain ⟨s, t, ht, hx⟩ := h; exact ⟨s, e, t, ht, e', hx⟩

theorem sendsOn_of_find {S : SysA Ev Env Out} {a s x : Nat} {i : Input Ev Env} {σ : Config}
    {t : Trans Env (Act Ev Out)} {e' : Ev} (h : (S.aut a).find i s σ = some t)
    (hx : Act.send x e' ∈ t.outputs) : S.SendsOn a i.event x e' :=
  ⟨s, t, List.mem_of_find?_eq_some h, hx⟩

/-- The reaction depends only on the deliveries of the events that `a` can send on `e`. -/
theorem exec_congrOn (S : SysA Ev Env Out) (env : Env) {del del' : Nat → Ev → World Out → World Out}
    (a : Nat) (e : Ev) (h : ∀ x e', S.SendsOn a e x e' → ∀ w, del x e' w = del' x e' w) (w : World Out) :
    S.exec env del a e w = S.exec env del' a e w := by
  unfold Sys.exec
  split
  · rfl
  · next t ht =>
    refine foldl_congr_mem _ (fun c hc w => ?_) _
    cases c with
    | out z => rfl
    | send x e' => exact h x e' (sendsOn_of_find ht hc) w

/-- An automaton without transitions on `e` does nothing. -/
theorem exec_idle (S : SysA Ev Env Out) (env : Env) (del : Nat → Ev → World Out → World Out) (a : Nat)
    (e : Ev) (h : ¬ (S.aut a).ReactsOn e) (w : World Out) : S.exec env del a e w = w := by
  unfold Sys.exec
  split
  · rfl
  · next t ht =>
    refine absurd ⟨w.1 a, fun h0 => ?_⟩ h
    have := List.mem_of_find?_eq_some ht
    simp only [h0] at this; simp at this

/-- Every event sent or passed to a nested automaton has a smaller rank: chains of events end. -/
structure Ranked (S : SysA Ev Env Out) (rk : Nat → Ev → Nat) : Prop where
  send : ∀ a ∈ S.ids, ∀ x ∈ S.ids, ∀ e e', S.SendsOn a e x e' → rk x e' < rk a e
  nest : ∀ a ∈ S.ids, ∀ c ∈ S.ids, ∀ s, c ∈ (S.aut a).nested s → ∀ e, rk c e < rk a e

/-- Delivery of `e` to `y`; unknown automata are skipped. -/
def Sys.del (S : SysA Ev Env Out) (env : Env) (f : Nat) (y : Nat) (e : Ev) (p : World Out × List Nat) :
    World Out × List Nat :=
  if y ∈ S.ids then S.deliver env f e p y else p

/-- A new delivery as a change of the world. -/
def newDel (del : Nat → Ev → World Out × List Nat → World Out × List Nat) (y : Nat) (e : Ev)
    (w : World Out) : World Out := (del y e (w, [])).1

theorem sendA_del (S : SysA Ev Env Out) (env : Env) (f : Nat) : S.sendA env f = newDel (S.del env f) := by
  funext y e w; unfold Sys.sendA newDel Sys.del; split <;> rfl

section
variable {S : SysA Ev Env Out} {rk : Nat → Ev → Nat}

theorem deliver_fuel (hr : Ranked S rk) (env : Env) (f : Nat) : ∀ (f' : Nat) (e : Ev)
    (p : World Out × List Nat) (x : Nat), x ∈ S.ids → rk x e < f → rk x e < f' →
      S.deliver env f e p x = S.deliver env f' e p x := by
  induction f with
  | zero => intro f' e p x _ h; omega
  | succ f ih =>
    intro f' e p x hx hf hf'
    cases f' with
    | zero => omega
    | succ f' =>
      rw [deliver_succ, deliver_succ]
      split
      · rfl
      · rw [exec_congrOn S env (del' := S.sendA env f') x e (fun y e' hy w => ?_)]
        · refine foldl_congr_mem _ (fun c hc p => ?_) _
          have hc' := mem_nestIn.1 hc
          have := hr.nest x hx c hc'.2 _ hc'.1 e
          exact ih f' e p c hc'.2 (by omega) (by omega)
        · unfold Sys.sendA
          split
          · next hyi =>
            have := hr.send x hx y hyi e e' hy
            rw [ih f' e' (w, []) y hyi (by omega) (by omega)]
          · rfl

theorem foldl_del_known (S : SysA Ev Env Out) (env : Env) (f : Nat) (e : Ev) (l : List Nat)
    (p : World Out × List Nat) :
    (l.filter (fun b => decide (b ∈ S.ids))).foldl (fun p c => S.del env f c e p) p =
      l.foldl (fun p c => S.del env f c e p) p := by
  induction l generalizing p with
  | nil => rfl
  | cons c l ih =>
    by_cases hc : c ∈ S.ids
    · rw [List.filter_cons_of_pos (by simpa using hc)]; exact ih _
    · rw [List.filter_cons_of_neg (by simpa using hc), ih, List.foldl_cons]
      congr 1
      unfold Sys.del; rw [if_neg hc]

/-- One delivery, unfolded once, with the same bound of depth everywhere. -/
theorem del_unfold (hr : Ranked S rk) (env : Env) (f : Nat) (hf : ∀ x ∈ S.ids, ∀ e, rk x e < f)
    (e : Ev) (p : World Out × List Nat) (x : Nat) (hx : x ∈ S.ids) :
    S.del env f x e p = if x ∈ p.2 then p else
      ((S.aut x).nested (p.1.1 x)).foldl (fun p c => S.del env f c e p)
        (S.exec env (newDel (S.del env f)) x e p.1, x :: p.2) := by
  have h0 : S.del env f x e p = S.deliver env (f + 1) e p x := by
    unfold Sys.del; rw [if_pos hx]
    exact deliver_fuel hr env f (f + 1) e p x hx (hf x hx e) (Nat.lt_succ_of_lt (hf x hx e))
  rw [h0, deliver_succ]
  split
  · rfl
  · rw [sendA_del, ← foldl_del_known]
    refine foldl_congr_mem _ (fun c hc p => ?_) _
    unfold Sys.del; rw [if_pos (mem_nestIn.1 hc).2]

end

theorem foldl_keepP {α : Type} {g : World Out × List Nat → α → World Out × List Nat} (b : Nat) (l : List α)
    (h : ∀ a ∈ l, ∀ p, (g p a).1.1 b = p.1.1 b) (p : World Out × List Nat) :
    (l.foldl g p).1.1 b = p.1.1 b := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))]
    exact h a (List.mem_cons_self ..) p

section
variable {S : SysA Ev Env Out} {ord : List Nat}

theorem Req2P.later {a x : Nat} (h2 : Req2P S ord) (ha : a ∈ S.ids) (hx : x ∈ S.ids)
    (ha2 : 2 ≤ ord.idxOf a) (hord : IsOrder S ord) (h : S.Sends a x) : ord.idxOf a < ord.idxOf x := by
  obtain ⟨hne, hle⟩ := h2 a ha x hx h
  unfold stepOf at hle
  have : ord.idxOf a ≠ ord.idxOf x := fun he => hne (idxOf_inj ((hord.2 a).2 ha) he)
  omega

/-- A delivery to an automaton after the first pair changes only automata not earlier than it. -/
theorem deliver_keep (hord : IsOrder S ord) (h1 : Req1 S ord) (h2 : Req2P S ord) (env : Env) (b : Nat)
    (f : Nat) : ∀ (e : Ev) (p : World Out × List Nat) (x : Nat), x ∈ S.ids → 2 ≤ ord.idxOf x →
      ord.idxOf b < ord.idxOf x → (S.deliver env f e p x).1.1 b = p.1.1 b := by
  induction f with
  | zero => intro e p x _ _ _; rfl
  | succ f ih =>
    intro e p x hx hx2 hb
    rw [deliver_succ]
    split
    · rfl
    · rw [foldl_keepP b _ (fun c hc p => ?_)]
      · refine exec_keep S env (fun h => by rw [h] at hb; omega) (fun y hy e w => ?_) e _
        unfold Sys.sendA
        split
        · next hyi =>
          have := h2.later hx hyi hx2 hord hy
          exact ih e (w, []) y hyi (by omega) (by omega)
        · rfl
      · have hc' := mem_nestIn.1 hc
        have := h1 x hx _ c hc'.1 hc'.2
        unfold Before at this
        exact ih e p c hc'.2 (by omega) (by omega)

theorem del_keep (hord : IsOrder S ord) (h1 : Req1 S ord) (h2 : Req2P S ord) (env : Env) (f : Nat)
    {b y : Nat} (hy : y ∈ S.ids → 2 ≤ ord.idxOf y ∧ ord.idxOf b < ord.idxOf y) (e : Ev)
    (p : World Out × List Nat) : (S.del env f y e p).1.1 b = p.1.1 b := by
  unfold Sys.del
  split
  · next h => exact deliver_keep hord h1 h2 env b f e p y h (hy h).1 (hy h).2
  · rfl

/-! ### Without callbacks chains of events are short -/

theorem ranked_of_noCallback {a b : Nat} {rest : List Nat} (hord : IsOrder S (a :: b :: rest))
    (h1 : Req1 S (a :: b :: rest)) (h2 : Req2P S (a :: b :: rest)) (hc : NoCallback S a b) :
    ∃ rk, Ranked S rk ∧ ∀ x ∈ S.ids, ∀ e, rk x e < S.ids.length + 4 := by
  classical
  generalize ho : a :: b :: rest = ord at hord h1 h2
  have hab : a ≠ b := by
    have := hord.1; rw [← ho] at this
    intro h; subst h; simp at this
  have ia : ord.idxOf a = 0 := by rw [← ho]; simp
  have ib : ord.idxOf b = 1 := by
    rw [← ho, List.idxOf_cons, beq_eq_false_iff_ne.2 hab]; simp
  have ige : ∀ z, z ≠ a → z ≠ b → 2 ≤ ord.idxOf z := by
    intro z hza hzb
    rw [← ho, List.idxOf_cons, beq_eq_false_iff_ne.2 (Ne.symm hza), List.idxOf_cons,
      beq_eq_false_iff_ne.2 (Ne.symm hzb)]
    simp only [cond_false]; omega
  have hn : ∀ z ∈ S.ids, ord.idxOf z < S.ids.length := fun z hz =>
    Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem ((hord.2 z).2 hz))
      (length_le_of_nodup _ _ hord.1 (fun a ha => (hord.2 a).1 ha))
  have nba : ∀ s, a ∈ S.ids → b ∈ S.ids → a ∉ (S.aut b).nested s := by
    intro s ha hb h
    have := h1 b hb s a h ha
    unfold Before at this; omega
  let n := S.ids.length
  let rk : Nat → Ev → Nat := fun z e =>
    if z = a then n + 1 + (if Arrives S a b e then 0 else 2)
    else if z = b then n + (if Arrives S b a e then 0 else 2)
    else n - ord.idxOf z
  have ra : ∀ e, rk a e = n + 1 + (if Arrives S a b e then 0 else 2) := fun e => if_pos rfl
  have rb : ∀ e, rk b e = n + (if Arrives S b a e then 0 else 2) := fun e => by
    show (if b = a then _ else _) = _; rw [if_neg (Ne.symm hab), if_pos rfl]
  have ro : ∀ z e, z ≠ a → z ≠ b → rk z e = n - ord.idxOf z := fun z e h h' => by
    show (if z = a then _ else _) = _; rw [if_neg h, if_neg h']
  have big : ∀ z e, (z = a ∨ z = b) → n ≤ rk z e := by
    rintro z e (rfl | rfl)
    · rw [ra]; omega
    · rw [rb]; omega
  have small : ∀ z ∈ S.ids, z ≠ a → z ≠ b → ∀ e, rk z e < n := by
    intro z hz h h' e
    have := hn z hz; have := ige z h h'
    rw [ro z e h h']; show S.ids.length - _ < S.ids.length; omega
  refine ⟨rk, ⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy e e' hs
    by_cases hy' : y = a ∨ y = b
    · by_cases hx' : x = a ∨ x = b
      · have hne := (h2 x hx y hy hs.sends).1
        rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
        · exact absurd rfl hne
        · have h3 : ¬ Arrives S x y e := fun h => hc.1 e e' h hs
          have h4 : Arrives S y x e' := Or.inl ⟨e, hs⟩
          rw [ra, rb, if_neg h3, if_pos h4]; omega
        · have h3 : ¬ Arrives S x y e := fun h => hc.2 e e' h hs
          have h4 : Arrives S y x e' := Or.inl ⟨e, hs⟩
          rw [ra, rb, if_neg h3, if_pos h4]; omega
        · exact absurd rfl hne
      · have hx2 := ige x (fun h => hx' (Or.inl h)) (fun h => hx' (Or.inr h))
        have := h2.later hx hy hx2 hord hs.sends
        rcases hy' with rfl | rfl <;> omega
    · have hya : y ≠ a := fun h => hy' (Or.inl h)
      have hyb : y ≠ b := fun h => hy' (Or.inr h)
      by_cases hx' : x = a ∨ x = b
      · exact Nat.lt_of_lt_of_le (small y hy hya hyb e') (big x e hx')
      · have hxa : x ≠ a := fun h => hx' (Or.inl h)
        have hxb : x ≠ b := fun h => hx' (Or.inr h)
        have := h2.later hx hy (ige x hxa hxb) hord hs.sends
        have := hn y hy
        rw [ro x e hxa hxb, ro y e' hya hyb]; show S.ids.length - _ < S.ids.length - _; omega
  · intro x hx c hcI s hcs e
    have hlt := h1 x hx s c hcs hcI
    unfold Before at hlt
    by_cases hc' : c = a ∨ c = b
    · rcases hc' with rfl | rfl
      · omega
      · have hxa : x = a := Classical.byContradiction fun h => by
          by_cases hxb : x = c
          · rw [hxb] at hlt; omega
          · have := ige x h hxb; omega
        subst hxa
        rw [ra, rb]
        by_cases h3 : Arrives S x c e
        · have h4 : Arrives S c x e := by
            rcases h3 with h3 | ⟨⟨s', h3⟩, _⟩
            · exact Or.inr ⟨⟨s, hcs⟩, h3⟩
            · exact absurd h3 (nba s' hx hcI)
          rw [if_pos h3, if_pos h4]; omega
        · rw [if_neg h3]; split <;> omega
    · have hca : c ≠ a := fun h => hc' (Or.inl h)
      have hcb : c ≠ b := fun h => hc' (Or.inr h)
      by_cases hx' : x = a ∨ x = b
      · exact Nat.lt_of_lt_of_le (small c hcI hca hcb e) (big x e hx')
      · have hxa : x ≠ a := fun h => hx' (Or.inl h)
        have hxb : x ≠ b := fun h => hx' (Or.inr h)
        have := hn c hcI
        rw [ro x e hxa hxb, ro c e hca hcb]; show S.ids.length - _ < S.ids.length - _; omega
  · intro x hx e
    by_cases hxa : x = a
    · subst hxa; rw [ra]; show S.ids.length + 1 + _ < _; split <;> omega
    · by_cases hxb : x = b
      · subst hxb; rw [rb]; show S.ids.length + _ < _; split <;> omega
      · have := small x hx hxa hxb e
        have : rk x e < S.ids.length := this
        omega

/-! ### The visit from the entry -/

/-- There is somebody in or below `z` who reacts on the event. -/
def Live (S : SysA Ev Env Out) (R : Nat → Prop) (z : Nat) : Prop := ∃ d, Below S z d ∧ R d

open Classical in
/-- The system without automata that cannot matter for the event, visited from `r`. -/
noncomputable def prune (S : SysA Ev Env Out) (R : Nat → Prop) (r : Nat) : SysA Ev Env Out where
  ids  := S.ids
  root := r
  aut  := fun a => { S.aut a with
    states := (S.aut a).states.map (fun l => l.filter (fun c => decide (Live S R c))) }

open Classical in
theorem prune_nested (R : Nat → Prop) (r a s : Nat) :
    ((prune S R r).aut a).nested s = ((S.aut a).nested s).filter (fun c => decide (Live S R c)) := by
  show ((S.aut a).states.map _).getD s [] = ((S.aut a).states.getD s []).filter _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (S.aut a).states[s]? <;> simp

open Classical in
theorem prune_nest (R : Nat → Prop) (r : Nat) (σ : Config) (a : Nat) :
    (prune S R r).nest σ a = (S.nest σ a).filter (fun c => decide (Live S R c)) := by
  unfold Sys.nest
  rw [prune_nested, List.filter_filter, List.filter_filter]
  refine List.filter_congr (fun c _ => ?_)
  exact Bool.and_comm _ _

theorem prune_below {R : Nat → Prop} {r y d : Nat} (h : Below (prune S R r) y d) : Below S y d := by
  classical
  induction h with
  | self => exact Below.self
  | deeper hc hi _ ih =>
    rw [prune_nested] at hc
    exact Below.deeper (List.mem_filter.1 hc).1 hi ih

theorem prune_under {R : Nat → Prop} {r x y d : Nat} (h : Under (prune S R r) x y d) : Under S x y d := by
  classical
  induction h with
  | self h => exact Under.self h
  | deeper h hc hi _ ih =>
    rw [prune_nested] at hc
    exact Under.deeper h (List.mem_filter.1 hc).1 hi ih

theorem prune_req1 (R : Nat → Prop) (r : Nat) (h1 : Req1 S ord) : Req1 (prune S R r) ord := by
  classical
  intro p hp s c hc hi
  rw [prune_nested] at hc
  exact h1 p hp s c (List.mem_filter.1 hc).1 hi

theorem prune_req3 (R : Nat → Prop) (r : Nat) (h3 : Req3On S ord R) : Req3On (prune S R r) ord R := by
  classical
  intro p hp s x y he hx hy u d hu hd hdu hRu hRd
  rw [prune_nested] at he
  exact h3 p hp s x y he.of_filter hx hy u d (prune_below hu) (prune_under hd) (prune_under hdu) hRu hRd

theorem Live.up {R : Nat → Prop} {p c s : Nat} (hc : c ∈ (S.aut p).nested s) (hi : c ∈ S.ids)
    (h : Live S R c) : Live S R p := by
  obtain ⟨d, hd, hR⟩ := h; exact ⟨d, Below.deeper hc hi hd, hR⟩

theorem prune_active {R : Nat → Prop} {r : Nat} {σ : Config} {z : Nat} (hz : Live S R z) :
    Active (prune S R r) σ z ↔ Active (S.at r) σ z := by
  classical
  constructor
  · intro h
    induction h with
    | root => exact Active.root (S := S.at r)
    | nested _ hc ih =>
      rw [prune_nest] at hc
      have hc' := List.mem_filter.1 hc
      have hcl := of_decide_eq_true hc'.2
      exact Active.nested (ih (Live.up (mem_nest.1 hc'.1).1 (mem_nest.1 hc'.1).2 hcl)) hc'.1
  · intro h
    induction h with
    | root => exact Active.root (S := prune S R r)
    | @nested p c _ hc ih =>
      have hc' : c ∈ S.nest σ p := hc
      refine Active.nested (ih (Live.up (mem_nest.1 hc').1 (mem_nest.1 hc').2 hz)) ?_
      rw [prune_nest]
      exact List.mem_filter.2 ⟨hc', by simpa using hz⟩

/-- A way down either avoids `x` or goes through it. -/
theorem below_cases {y d : Nat} (x : Nat) (h : Below S y d) : Under S x y d ∨ Below S y x := by
  induction h with
  | @self y =>
    by_cases hy : y = x
    · exact Or.inr (hy ▸ Below.self)
    · exact Or.inl (Under.self hy)
  | @deeper y s c d hc hi _ ih =>
    by_cases hy : y = x
    · exact Or.inr (hy ▸ Below.self)
    · rcases ih with ih | ih
      · exact Or.inl (Under.deeper hy hc hi ih)
      · exact Or.inr (Below.deeper hc hi ih)

theorem Under.trans {x y b d : Nat} (h : Under S x y b) (h' : Under S x b d) : Under S x y d := by
  induction h with
  | self => exact h'
  | deeper hy hc hi _ ih => exact Under.deeper hy hc hi (ih h')

theorem Under.last_ne {x y d : Nat} (h : Under S x y d) : d ≠ x := by
  induction h <;> assumption

theorem Below.ids {y d : Nat} (h : Below S y d) (hy : y ∈ S.ids) : d ∈ S.ids := by
  induction h with
  | self => exact hy
  | deeper _ hi _ ih => exact ih hi

theorem Under.toBelow {x y d : Nat} (h : Under S x y d) : Below S y d := by
  induction h with
  | self => exact Below.self
  | deeper _ hc hi _ ih => exact Below.deeper hc hi ih

theorem Below.lt (h1 : Req1 S ord) {y d : Nat} (hy : y ∈ S.ids) (h : Below S y d) (hne : y ≠ d) :
    ord.idxOf y < ord.idxOf d := by
  cases h with
  | self => exact absurd rfl hne
  | deeper hc hi h => exact Nat.lt_of_lt_of_le (h1 _ hy _ _ hc hi) (h.le h1 hi)

/-- If `u` reacted in the part of `x`, and `b` is visited later in the part of `y` and somebody below `b` reacts, then
`b` is multiplied before `u`. -/
theorem later_part {R : Nat → Prop} (h1 : Req1 S ord) (h3 : Req3On S ord R) {p s x y u b : Nat}
    (hp : p ∈ S.ids) (he : Earlier ((S.aut p).nested s) x y) (hx : x ∈ S.ids) (hy : y ∈ S.ids)
    (hu : Below S x u) (hRu : R u) (hb : Under S x y b) (hbu : Under S u y b) (hl : Live S R b) :
    ord.idxOf b < ord.idxOf u := by
  obtain ⟨d, hd, hRd⟩ := hl
  have hbi := hb.toBelow.ids hy
  rcases below_cases x hd with hx' | hx'
  · rcases below_cases u hd with hu' | hu'
    · exact Nat.lt_of_le_of_lt (hd.le h1 hbi) (h3 p hp s x y he hx hy u d hu (hb.trans hx') (hbu.trans hu') hRu hRd)
    · exact hu'.lt h1 hbi hbu.last_ne
  · exact Nat.lt_of_lt_of_le (hx'.lt h1 hbi hb.last_ne) (hu.le h1 hx)

/-- Simple facts about the walk: the set of visited automata grows, and whoever reacted new is below the
beginning and is visited. -/
theorem walk_new (T : SysA Ev Env Out) (σ : Config) (f : Nat) : ∀ (p : List Nat × List Nat) (a : Nat),
    (∀ x ∈ p.1, x ∈ (walk (T.nest σ) f p a).1) ∧
    ∀ u ∈ (walk (T.nest σ) f p a).2, u ∈ p.2 ∨
      (Below T a u ∧ u ∈ (walk (T.nest σ) f p a).1 ∧ a ∈ (walk (T.nest σ) f p a).1) := by
  induction f with
  | zero => intro p a; exact ⟨fun _ h => h, fun _ h => Or.inl h⟩
  | succ f ih =>
    intro p a
    by_cases ha : a ∈ p.1
    · simp only [walk, ha, if_true]; exact ⟨fun _ h => h, fun _ h => Or.inl h⟩
    · simp only [walk, ha, if_false]
      have fold : ∀ (l : List Nat) (p : List Nat × List Nat), (∀ c ∈ l, c ∈ T.nest σ a) →
          (∀ x ∈ p.1, x ∈ (l.foldl (walk (T.nest σ) f) p).1) ∧
          ∀ u ∈ (l.foldl (walk (T.nest σ) f) p).2, u ∈ p.2 ∨
            (Below T a u ∧ u ∈ (l.foldl (walk (T.nest σ) f) p).1) := by
        intro l
        induction l with
        | nil => intro p _; exact ⟨fun _ h => h, fun _ h => Or.inl h⟩
        | cons c l ihl =>
          intro p hl
          obtain ⟨m1, n1⟩ := ih p c
          obtain ⟨m2, n2⟩ := ihl (walk (T.nest σ) f p c) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          refine ⟨fun x hx => m2 x (m1 x hx), fun u hu => ?_⟩
          rcases n2 u hu with h | h
          · rcases n1 u h with h | ⟨h, h', _⟩
            · exact Or.inl h
            · have hc := mem_nest.1 (hl c (List.mem_cons_self ..))
              exact Or.inr ⟨Below.deeper hc.1 hc.2 h, m2 u h'⟩
          · exact Or.inr h
      obtain ⟨m, n⟩ := fold (T.nest σ a) (a :: p.1, p.2) (fun _ h => h)
      have hin := m a (List.mem_cons_self ..)
      refine ⟨fun x hx => m x (List.mem_cons_of_mem _ hx), fun u hu => ?_⟩
      rcases List.mem_append.1 hu with hu | hu
      · rcases n u hu with h | ⟨h, h'⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, h', hin⟩
      · rw [List.mem_singleton.1 hu]; exact Or.inr ⟨Below.self, hin, hin⟩

/-- The automata of the list react one after another; addressed events are really delivered. -/
def Sys.reactAll (S : SysA Ev Env Out) (depth : Nat) (i : Input Ev Env) (l : List Nat) (w : World Out) :
    World Out :=
  l.foldl (fun w a => S.exec i.env (S.sendA i.env depth) a i.event w) w

/-- If nobody in or below `a` reacts, the visit of `a` changes nothing important. -/
theorem visit_dead {R : Nat → Prop} (i : Input Ev Env) (hR : ∀ z, ¬ R z → ¬ (S.aut z).ReactsOn i.event)
    (depth r : Nat) (f : Nat) : ∀ (p : World Out × List Nat) (a : Nat), ¬ Live S R a →
      ((S.at r).visitA i depth f p a).1 = p.1 ∧
      ∀ z, Live S R z → (z ∈ ((S.at r).visitA i depth f p a).2 ↔ z ∈ p.2) := by
  induction f with
  | zero => intro p a _; exact ⟨rfl, fun _ _ => Iff.rfl⟩
  | succ f ih =>
    intro p a ha
    by_cases hd : a ∈ p.2
    · simp [Sys.visitA, hd]
    · simp only [Sys.visitA, hd, if_false]
      have fold : ∀ (l : List Nat) (p : World Out × List Nat), (∀ c ∈ l, ¬ Live S R c) →
          (l.foldl ((S.at r).visitA i depth f) p).1 = p.1 ∧
          ∀ z, Live S R z → (z ∈ (l.foldl ((S.at r).visitA i depth f) p).2 ↔ z ∈ p.2) := by
        intro l
        induction l with
        | nil => intro p _; exact ⟨rfl, fun _ _ => Iff.rfl⟩
        | cons c l ihl =>
          intro p hl
          obtain ⟨e1, m1⟩ := ih p c (hl c (List.mem_cons_self ..))
          obtain ⟨e2, m2⟩ := ihl ((S.at r).visitA i depth f p c)
            (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          exact ⟨by rw [List.foldl_cons, e2, e1], fun z hz => by rw [List.foldl_cons, m2 z hz, m1 z hz]⟩
      obtain ⟨e1, m1⟩ := fold ((S.at r).nest p.1.1 a) (p.1, a :: p.2) (fun c hc hl => by
        have hc' : c ∈ S.nest p.1.1 a := hc
        exact ha (Live.up (mem_nest.1 hc').1 (mem_nest.1 hc').2 hl))
      have hra : ¬ (S.aut a).ReactsOn i.event := hR a (fun h => ha ⟨a, Below.self, h⟩)
      refine ⟨?_, fun z hz => ?_⟩
      · rw [e1]; exact exec_idle (S.at r) i.env _ a i.event hra _
      · rw [m1 z hz, List.mem_cons]
        exact ⟨fun h => h.resolve_left (fun e => ha (e ▸ hz)), Or.inr⟩

/-- The visit of the system from the entry follows the walk in the pruned system, computed from the states
BEFORE the step. -/
theorem visit_syncF {R : Nat → Prop} (hord : IsOrder S ord) (h1 : Req1 S ord) (h2 : Req2P S ord)
    (h3 : Req3On S ord R) (i : Input Ev Env) (hR : ∀ z, ¬ R z → ¬ (S.aut z).ReactsOn i.event)
    (depth r : Nat) (σ0 : Config) (f : Nat) :
    ∀ (a : Nat) (D D' N : List Nat), a ∈ S.ids → Live S R a → (∀ u ∈ N, u ∈ S.ids ∧ u ∈ D') →
      (∀ z, Live S R z → (z ∈ D ↔ z ∈ D')) →
      (N = [] ∨ 0 < ord.idxOf a) →
      (∀ u ∈ N, R u → ∀ b, Fresh S D' a b → Live S R b → ord.idxOf b < ord.idxOf u) →
      let r1 := (S.at r).visitA i depth f (S.reactAll depth i N (σ0, []), D) a
      let r2 := walk ((prune S R r).nest σ0) f (D', N) a
      r1.1 = S.reactAll depth i r2.2 (σ0, []) ∧ (∀ z, Live S R z → (z ∈ r1.2 ↔ z ∈ r2.1)) ∧
      (∀ u ∈ r2.2, u ∈ S.ids ∧ u ∈ r2.1) := by
  classical
  induction f with
  | zero => intro a D D' N _ _ hN hD _ _; exact ⟨rfl, hD, hN⟩
  | succ f ih =>
    intro a D D' N ha hla hN hD h0 hpre
    by_cases hd : a ∈ D'
    · have hd' : a ∈ D := (hD a hla).2 hd
      simp only [walk, Sys.visitA, hd, hd', if_true]
      exact ⟨trivial, hD, hN⟩
    have hd' : a ∉ D := fun h => hd ((hD a hla).1 h)
    -- nobody who already reacted could change the state of `a`
    have hσ : (S.reactAll depth i N (σ0, [])).1 a = σ0 a := by
      refine foldl_keep a N (fun u hu w => ?_) _
      by_cases hRu : R u
      · have hlt := hpre u hu hRu a (fun x hx => Under.self (fun h => hd (h ▸ hx))) hla
        have ha0 : 0 < ord.idxOf a := by
          rcases h0 with h0 | h0
          · rw [h0] at hu; simp at hu
          · exact h0
        have hui := (hN u hu).1
        refine exec_keep S i.env (fun h => by rw [h] at hlt; omega) (fun y hy e w => ?_) _ _
        rw [sendA_del]
        refine del_keep hord h1 h2 i.env depth (fun hyi => ?_) e _
        have := h2.later hui hyi (by omega) hord hy
        omega
      · rw [exec_idle S i.env _ u i.event (hR u hRu)]
    have hnest : (S.at r).nest (S.reactAll depth i N (σ0, [])).1 a = S.nest σ0 a := by
      show S.nest _ a = _
      simp [Sys.nest, hσ]
    -- children of `a`
    have fold : ∀ (l pre D D' N : List Nat), S.nest σ0 a = pre ++ l → 
        (∀ u ∈ N, u ∈ S.ids ∧ u ∈ D') → (∀ z, Live S R z → (z ∈ D ↔ z ∈ D')) → a ∈ D' →
        (∀ u ∈ N, R u → ∀ c ∈ l, ∀ b, Fresh S D' c b → Live S R b → ord.idxOf b < ord.idxOf u) →
        let r1 := l.foldl ((S.at r).visitA i depth f) (S.reactAll depth i N (σ0, []), D)
        let r2 := (l.filter (fun c => decide (Live S R c))).foldl (walk ((prune S R r).nest σ0) f) (D', N)
        r1.1 = S.reactAll depth i r2.2 (σ0, []) ∧ (∀ z, Live S R z → (z ∈ r1.2 ↔ z ∈ r2.1)) ∧
        (∀ u ∈ r2.2, u ∈ S.ids ∧ u ∈ r2.1) := by
      intro l
      induction l with
      | nil => intro pre D D' N _ hN hD _ _; exact ⟨rfl, hD, hN⟩
      | cons c l ihl =>
        intro pre D D' N hl hN hD haD hpre
        have hc : c ∈ S.nest σ0 a := by rw [hl]; simp
        have hc' := mem_nest.1 hc
        by_cases hlc : Live S R c
        · rw [List.filter_cons_of_pos (by simpa using hlc), List.foldl_cons, List.foldl_cons]
          have hpos : 0 < ord.idxOf c := Nat.lt_of_le_of_lt (Nat.zero_le _) (h1 a ha _ c hc'.1 hc'.2)
          obtain ⟨e1, m1, n1⟩ := ih c D D' N hc'.2 hlc hN hD (Or.inr hpos)
            (fun u hu hRu => hpre u hu hRu c (List.mem_cons_self ..))
          obtain ⟨g1, g2⟩ := walk_new (prune S R r) σ0 f (D', N) c
          have hpair : (S.at r).visitA i depth f (S.reactAll depth i N (σ0, []), D) c =
            (S.reactAll depth i (walk ((prune S R r).nest σ0) f (D', N) c).2 (σ0, []),
              ((S.at r).visitA i depth f (S.reactAll depth i N (σ0, []), D) c).2) := Prod.ext e1 rfl
          rw [hpair]
          refine ihl (pre ++ [c]) _ (walk ((prune S R r).nest σ0) f (D', N) c).1
            (walk ((prune S R r).nest σ0) f (D', N) c).2 (by simp [hl]) n1 m1 (g1 a haD) ?_
          intro u hu hRu c' hc'l b hb hlb
          rcases g2 u hu with h | ⟨h, h', h''⟩
          · exact hpre u h hRu c' (List.mem_cons_of_mem _ hc'l) b (fun x hx => hb x (g1 x hx)) hlb
          · have hcc : c' ∈ S.nest σ0 a := by rw [hl]; simp [hc'l]
            have he : Earlier (S.nest σ0 a) c c' := ⟨pre, l, hl, hc'l⟩
            exact later_part h1 h3 ha he.of_filter hc'.2 (mem_nest.1 hcc).2 (prune_below h) hRu
              (hb c h'') (hb u h') hlb
        · rw [List.filter_cons_of_neg (by simpa using hlc), List.foldl_cons]
          obtain ⟨e1, m1⟩ := visit_dead i hR depth r f (S.reactAll depth i N (σ0, []), D) c hlc
          have hpair : (S.at r).visitA i depth f (S.reactAll depth i N (σ0, []), D) c =
            (S.reactAll depth i N (σ0, []),
              ((S.at r).visitA i depth f (S.reactAll depth i N (σ0, []), D) c).2) := Prod.ext e1 rfl
          rw [hpair]
          exact ihl (pre ++ [c]) _ D' N (by simp [hl]) hN (fun z hz => (m1 z hz).trans (hD z hz)) haD
            (fun u hu hRu c' hc'l => hpre u hu hRu c' (List.mem_cons_of_mem _ hc'l))
    obtain ⟨e1, m1, n1⟩ := fold (S.nest σ0 a) [] (a :: D) (a :: D') N (by simp)
      (fun u hu => ⟨(hN u hu).1, List.mem_cons_of_mem _ (hN u hu).2⟩)
      (fun z hz => by rw [List.mem_cons, List.mem_cons, hD z hz]) (List.mem_cons_self ..)
      (by
        intro u hu hRu c hc b hb hlb
        have hc' := mem_nest.1 hc
        refine hpre u hu hRu b (fun x hx => ?_) hlb
        exact Under.deeper (fun h => hd (h ▸ hx)) hc'.1 hc'.2 (hb x (List.mem_cons_of_mem _ hx)))
    obtain ⟨g1, _⟩ := walk_new (prune S R r) σ0 (f + 1) (D', N) a
    simp only [walk, Sys.visitA, hd, hd', if_false, hnest, prune_nest] at e1 m1 n1 ⊢
    have hin : a ∈ (((S.nest σ0 a).filter (fun c => decide (Live S R c))).foldl
        (walk ((prune S R r).nest σ0) f) (a :: D', N)).1 := by
      have := (walk_new (prune S R r) σ0 (f + 1) (D', N) a).2 a (by
        simp only [walk, hd, if_false]; simp)
      rcases this with h | ⟨_, h, _⟩
      · exact absurd (hN a h).2 hd
      · simpa only [walk, hd, if_false, prune_nest] using h
    refine ⟨?_, m1, ?_⟩
    · rw [e1, sendA_at]
      simp [Sys.reactAll, List.foldl_append]
      rfl
    · intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · exact n1 u hu
      · rw [List.mem_singleton.1 hu]; exact ⟨ha, hin⟩

/-- Automata without a transition on the event may be left out. -/
theorem reactAll_filter (depth : Nat) (i : Input Ev Env) (p : Nat → Bool)
    (hp : ∀ a, p a = false → ¬ (S.aut a).ReactsOn i.event) (l : List Nat) (w : World Out) :
    S.reactAll depth i (l.filter p) w = S.reactAll depth i l w := by
  induction l generalizing w with
  | nil => rfl
  | cons a l ih =>
    cases hpa : p a with
    | true => rw [List.filter_cons_of_pos hpa]; exact ih _
    | false =>
      rw [List.filter_cons_of_neg (by simp [hpa]), ih]
      show _ = S.reactAll depth i l (S.exec _ _ a _ w)
      rw [exec_idle S _ _ a _ (hp a hpa)]

theorem active_below {r : Nat} {σ : Config} {z : Nat} (h : Active (S.at r) σ z) : Below S r z := by
  have snoc : ∀ {y p c s}, Below S y p → c ∈ (S.aut p).nested s → c ∈ S.ids → Below S y c := by
    intro y p c s h hc hi
    induction h with
    | self => exact Below.deeper hc hi Below.self
    | deeper hc' hi' _ ih => exact Below.deeper hc' hi' (ih hc)
  induction h with
  | root => exact Below.self
  | @nested p c _ hc ih =>
    have hc' : c ∈ S.nest σ p := hc
    exact snoc ih (mem_nest.1 hc').1 (mem_nest.1 hc').2

open Classical in
/-- One step that begins at `r`: the automata active from `r` before the step react one after
another in the multiplication order read backwards. -/
theorem stepF_eq (hord : IsOrder S ord) (h1 : Req1 S ord) (h2 : Req2P S ord) (depth : Nat)
    (hdepth : ord.length ≤ depth) (i : Input Ev Env)
    (h3 : Req3On S ord (fun a => (S.aut a).ReactsOn i.event)) (r : Nat) (hr : r ∈ S.ids) (σ : Config) :
    (S.at r).stepA depth i σ =
      S.reactAll depth i (ord.reverse.filter (fun a => decide (Active (S.at r) σ a))) (σ, []) := by
  let R : Nat → Prop := fun a => (S.aut a).ReactsOn i.event
  have hR : ∀ z, ¬ R z → ¬ (S.aut z).ReactsOn i.event := fun _ h => h
  have hp : ∀ a, decide (R a) = false → ¬ (S.aut a).ReactsOn i.event := fun a h => by simpa using h
  have hsort : ∀ L : List Nat, L.Pairwise (fun a b => R a → R b → ord.idxOf b < ord.idxOf a) →
      (∀ a, R a → (a ∈ L ↔ Active (S.at r) σ a)) →
      S.reactAll depth i L (σ, []) =
        S.reactAll depth i (ord.reverse.filter (fun a => decide (Active (S.at r) σ a))) (σ, []) := by
    intro L hL hm
    rw [← reactAll_filter depth i _ hp L, ← reactAll_filter depth i _ hp (List.filter _ ord.reverse)]
    congr 1
    refine sorted_ext ord.idxOf _ _ ?_ ?_ (fun a => ?_)
    · refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) (hL.filter _)
      exact hab (by simpa using (List.mem_filter.1 ha).2) (by simpa using (List.mem_filter.1 hb).2)
    · exact ((List.pairwise_reverse.2 (pairwise_idxOf ord hord.1)).filter _).filter _
    · simp only [List.mem_filter, List.mem_reverse, decide_eq_true_eq]
      constructor
      · rintro ⟨h, hRa⟩
        have := (hm a hRa).1 h
        exact ⟨⟨(hord.2 a).2 (Active.mem_ids (S := S.at r) hr this), this⟩, hRa⟩
      · rintro ⟨⟨_, h⟩, hRa⟩
        exact ⟨(hm a hRa).2 h, hRa⟩
  unfold Sys.stepA
  by_cases hl : Live S R r
  · have hs := (visit_syncF hord h1 h2 h3 i hR depth r σ depth r [] [] [] hr hl (by simp)
      (fun _ _ => Iff.rfl) (Or.inl rfl) (by simp)).1
    have hspec := visitOrder_spec (prune S R r) ord hord hr R (prune_req1 R r h1) (prune_req3 R r h3)
      depth hdepth σ
    show ((S.at r).visitA i depth depth (S.reactAll depth i [] (σ, []), []) r).1 = _
    rw [hs]
    refine hsort _ hspec.1 (fun a hRa => ?_)
    exact (hspec.2 a).trans (prune_active ⟨a, Below.self, hRa⟩)
  · show ((S.at r).visitA i depth depth ((σ, []), []) r).1 = _
    rw [(visit_dead i hR depth r depth ((σ, []), []) r hl).1]
    refine hsort [] List.Pairwise.nil (fun a hRa => ?_)
    refine ⟨fun h => by simp at h, fun h => absurd ⟨a, active_below h, hRa⟩ hl⟩

end

end Fsm
