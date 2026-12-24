/-
Facts about the SYSTEM with addressed events (no products here).

* `deliver_tree`  : if below the receivers the nesting is a tree, the set of visited automata
                    in a delivery is not needed (`deliver0` has no such set);
* `deliver0_fuel` : the bound of depth is not important when it is big enough;
* `stepA_eq`      : under requirements 1, 2, 3 one step of the system = the active automata (active
                    BEFORE the step) react one after another in the multiplication order read
                    backwards, although addressed events change other states during the step.
-/
import FsmProduct.AddrBasic

namespace Fsm

variable {Ev Env Out : Type}

/-! ### Small facts about lists of actions -/

theorem foldl_congr_mem {α β : Type} {g g' : β → α → β} (l : List α)
    (h : ∀ a ∈ l, ∀ b, g b a = g' b a) (b : β) : l.foldl g b = l.foldl g' b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, List.foldl_cons, h a (List.mem_cons_self ..)]
    exact ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha')) _

theorem foldl_keep {α : Type} {g : World Out → α → World Out} (b : Nat) (l : List α)
    (h : ∀ a ∈ l, ∀ w, (g w a).1 b = w.1 b) (w : World Out) : (l.foldl g w).1 b = w.1 b := by
  induction l generalizing w with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))]
    exact h a (List.mem_cons_self ..) w

theorem sends_of_find {S : SysA Ev Env Out} {a s x : Nat} {i : Input Ev Env} {σ : Config}
    {t : Trans Env (Act Ev Out)} {e' : Ev} (h : (S.aut a).find i s σ = some t)
    (hx : Act.send x e' ∈ t.outputs) : S.Sends a x :=
  ⟨s, i.event, t, List.mem_of_find?_eq_some h, e', hx⟩

/-- The reaction depends only on the deliveries to the automata that `a` can address. -/
theorem exec_congr (S : SysA Ev Env Out) (env : Env) {del del' : Nat → Ev → World Out → World Out}
    (a : Nat) (h : ∀ x, S.Sends a x → ∀ e w, del x e w = del' x e w) (e : Ev) (w : World Out) :
    S.exec env del a e w = S.exec env del' a e w := by
  unfold Sys.exec
  split
  · rfl
  · next t ht =>
    refine foldl_congr_mem _ (fun c hc w => ?_) _
    cases c with
    | out z => rfl
    | send x e' => exact h x (sends_of_find ht hc) e' w

/-- The reaction of `a` changes the state of `b` only through deliveries. -/
theorem exec_keep (S : SysA Ev Env Out) (env : Env) {del : Nat → Ev → World Out → World Out}
    {a b : Nat} (hb : b ≠ a) (h : ∀ x, S.Sends a x → ∀ e w, (del x e w).1 b = w.1 b)
    (e : Ev) (w : World Out) : (S.exec env del a e w).1 b = w.1 b := by
  unfold Sys.exec
  split
  · rfl
  · next t ht =>
    rw [foldl_keep b _ (fun c hc w => ?_)]
    · exact upd_other _ _ hb
    · cases c with
      | out z => rfl
      | send x e' => exact h x (sends_of_find ht hc) e' w

/-! ### Delivery without the set of visited automata -/

/-- Delivery that does not remember who already got the event. -/
def Sys.deliver0 (S : SysA Ev Env Out) (env : Env) : Nat → Ev → World Out → Nat → World Out
  | 0,     _, w, _ => w
  | f + 1, e, w, x =>
    let send := fun y e' w => if y ∈ S.ids then S.deliver0 env f e' w y else w
    (S.nestIn x (w.1 x)).foldl (S.deliver0 env f e) (S.exec env send x e w)

def Sys.send0 (S : SysA Ev Env Out) (env : Env) (f : Nat) (y : Nat) (e : Ev) (w : World Out) :
    World Out :=
  if y ∈ S.ids then S.deliver0 env f e w y else w

theorem deliver0_succ (S : SysA Ev Env Out) (env : Env) (f : Nat) (e : Ev) (w : World Out) (x : Nat) :
    S.deliver0 env (f + 1) e w x =
      (S.nestIn x (w.1 x)).foldl (S.deliver0 env f e) (S.exec env (S.send0 env f) x e w) := rfl

theorem deliver_succ (S : SysA Ev Env Out) (env : Env) (f : Nat) (e : Ev)
    (p : World Out × List Nat) (x : Nat) :
    S.deliver env (f + 1) e p x = if x ∈ p.2 then p else
      (S.nestIn x (p.1.1 x)).foldl (S.deliver env f e)
        (S.exec env (S.sendA env f) x e p.1, x :: p.2) := rfl

theorem mem_nestIn {S : SysA Ev Env Out} {a s c : Nat} :
    c ∈ S.nestIn a s ↔ c ∈ (S.aut a).nested s ∧ c ∈ S.ids := by
  simp [Sys.nestIn]

section
variable {S : SysA Ev Env Out} {ord : List Nat}

/-- A delivery to `x` changes only `x` and automata multiplied later. -/
theorem deliver0_keep (h1 : Req1 S ord) (h2 : Req2 S ord) (env : Env) (b : Nat) (f : Nat) :
    ∀ (e : Ev) (w : World Out) (x : Nat), x ∈ S.ids → ord.idxOf b < ord.idxOf x →
      (S.deliver0 env f e w x).1 b = w.1 b := by
  induction f with
  | zero => intro e w x _ _; rfl
  | succ f ih =>
    intro e w x hx hb
    rw [deliver0_succ, foldl_keep b _ (fun c hc w => ?_)]
    · refine exec_keep S env (fun h => by rw [h] at hb; omega) (fun y hy e w => ?_) e w
      unfold Sys.send0
      split
      · next hyi => exact ih e w y hyi (Nat.lt_trans hb (h2 x hx y hyi hy))
      · rfl
    · have hc' := mem_nestIn.1 hc
      exact ih e w c hc'.2 (Nat.lt_trans hb (h1 x hx _ c hc'.1 hc'.2))

theorem send0_keep (h1 : Req1 S ord) (h2 : Req2 S ord) (env : Env) (f : Nat) {b y : Nat}
    (hb : ord.idxOf b < ord.idxOf y) (e : Ev) (w : World Out) :
    (S.send0 env f y e w).1 b = w.1 b := by
  unfold Sys.send0
  split
  · next hy => exact deliver0_keep h1 h2 env b f e w y hy hb
  · rfl

/-- The bound of depth is not important if it is big enough. -/
theorem deliver0_fuel (hord : IsOrder S ord) (h1 : Req1 S ord) (h2 : Req2 S ord) (env : Env)
    (f : Nat) : ∀ (f' : Nat) (e : Ev) (w : World Out) (x : Nat), x ∈ S.ids →
      ord.length ≤ f + ord.idxOf x → ord.length ≤ f' + ord.idxOf x →
      S.deliver0 env f e w x = S.deliver0 env f' e w x := by
  have hlt : ∀ x ∈ S.ids, ord.idxOf x < ord.length :=
    fun x hx => List.idxOf_lt_length_of_mem ((hord.2 x).2 hx)
  induction f with
  | zero => intro f' e w x hx hf _; have := hlt x hx; omega
  | succ f ih =>
    intro f' e w x hx hf hf'
    cases f' with
    | zero => have := hlt x hx; omega
    | succ f' =>
      rw [deliver0_succ, deliver0_succ]
      rw [exec_congr S env (del' := S.send0 env f') x (fun y hy e w => ?_)]
      · refine foldl_congr_mem _ (fun c hc w => ?_) _
        have hc' := mem_nestIn.1 hc
        have := h1 x hx _ c hc'.1 hc'.2
        unfold Before at this
        exact ih f' e w c hc'.2 (by omega) (by omega)
      · unfold Sys.send0
        split
        · next hyi =>
          have := h2 x hx y hyi hy
          unfold Before at this
          exact ih f' e w y hyi (by omega) (by omega)
        · rfl

/-- One delivery, unfolded once, with the same bound of depth everywhere. -/
theorem send0_unfold (hord : IsOrder S ord) (h1 : Req1 S ord) (h2 : Req2 S ord) (env : Env)
    (f : Nat) (hf : ord.length ≤ f) (e : Ev) (w : World Out) (x : Nat) (hx : x ∈ S.ids) :
    S.send0 env f x e w = (S.nestIn x (w.1 x)).foldl (fun w c => S.send0 env f c e w)
      (S.exec env (S.send0 env f) x e w) := by
  have hf' : S.send0 env f x e w = S.deliver0 env (f + 1) e w x := by
    unfold Sys.send0; rw [if_pos hx]
    exact deliver0_fuel hord h1 h2 env f (f + 1) e w x hx (by omega) (by omega)
  rw [hf', deliver0_succ]
  refine foldl_congr_mem _ (fun c hc w => ?_) _
  unfold Sys.send0; rw [if_pos (mem_nestIn.1 hc).2]

/-! ### The set of visited automata is not needed below the receivers -/

/-- Below `r` the nesting is a tree. -/
def TreeAt (S : SysA Ev Env Out) (r : Nat) : Prop :=
  (∀ p, Below S r p → ∀ s, ((S.aut p).nested s).Nodup) ∧
  (∀ p q, Below S r p → Below S r q → ∀ s s' c, c ∈ S.ids →
    c ∈ (S.aut p).nested s → c ∈ (S.aut q).nested s' → p = q)

theorem Below.last {y d : Nat} (h : Below S y d) :
    d = y ∨ ∃ q s, Below S y q ∧ d ∈ (S.aut q).nested s ∧ d ∈ S.ids ∧ (y ∈ S.ids → q ∈ S.ids) := by
  induction h with
  | self => exact Or.inl rfl
  | @deeper y s c d hc hi _ ih =>
    rcases ih with ih | ⟨q, s', hq, hd, hdi, hqi⟩
    · exact Or.inr ⟨y, s, Below.self, ih ▸ hc, ih ▸ hi, id⟩
    · exact Or.inr ⟨q, s', Below.deeper hc hi hq, hd, hdi, fun _ => hqi hi⟩

/-- Different neighbours have nothing common below them. -/
theorem tree_disjoint (h1 : Req1 S ord) {x s c c' : Nat} (hx : x ∈ S.ids) (ht : TreeAt S x)
    (hc : c ∈ (S.aut x).nested s) (hc' : c' ∈ (S.aut x).nested s) (hi : c ∈ S.ids) (hi' : c' ∈ S.ids)
    (hne : c ≠ c') (n : Nat) : ∀ d, ord.idxOf d < n → Below S c d → Below S c' d → False := by
  -- a child of `x` cannot be nested below another child of `x`
  have key : ∀ c c', c ∈ (S.aut x).nested s → c' ∈ (S.aut x).nested s → c ∈ S.ids → c' ∈ S.ids →
      c ≠ c' → Below S c' c → False := by
    intro c c' hc hc' hi hi' hne hb
    rcases hb.last with h | ⟨q, s', hq, hd, _, _⟩
    · exact hne h
    · have : q = x := ht.2 q x (Below.deeper hc' hi' hq) Below.self s' s c hi hd hc
      have h3 := hq.le h1 hi'
      have h4 := h1 x hx s c' hc' hi'
      unfold Before at h4
      rw [this] at h3; omega
  induction n with
  | zero => intro d h; omega
  | succ n ih =>
    intro d hdn hb hb'
    rcases hb.last with h | ⟨q, sq, hq, hd, hdi, hqi⟩
    · exact key c c' hc hc' hi hi' hne (h ▸ hb')
    · rcases hb'.last with h' | ⟨q', sq', hq', hd', _, _⟩
      · exact key c' c hc' hc hi' hi (Ne.symm hne) (h' ▸ hb)
      · have hqq : q = q' :=
          ht.2 q q' (Below.deeper hc hi hq) (Below.deeper hc' hi' hq') sq sq' d hdi hd hd'
        have := h1 q (hqi hi) sq d hd hdi
        unfold Before at this
        exact ih q (by omega) hq (hqq ▸ hq')

/-- `deliver` and `deliver0` do the same. -/
theorem deliver_tree (h1 : Req1 S ord) (ht : ReceiverTree S) (env : Env) (f : Nat) :
    ∀ (e : Ev) (w : World Out) (D : List Nat) (x : Nat), x ∈ S.ids → TreeAt S x →
      (∀ d, Below S x d → d ∉ D) →
      (S.deliver env f e (w, D) x).1 = S.deliver0 env f e w x ∧
      ∀ d ∈ (S.deliver env f e (w, D) x).2, d ∈ D ∨ Below S x d := by
  induction f with
  | zero => intro e w D x _ _ _; exact ⟨rfl, fun d hd => Or.inl hd⟩
  | succ f ih =>
    intro e w D x hx hT hD
    rw [deliver_succ, if_neg (hD x Below.self), deliver0_succ]
    have hexec : S.exec env (S.sendA env f) x e w = S.exec env (S.send0 env f) x e w := by
      refine exec_congr S env x (fun y hy e' w' => ?_) e w
      unfold Sys.sendA Sys.send0
      split
      · next hyi => exact (ih e' w' [] y hyi (ht x hx y hyi hy) (by simp)).1
      · rfl
    have fold : ∀ (l : List Nat) (v : World Out) (D : List Nat), l.Nodup →
        (∀ c ∈ l, c ∈ S.nestIn x (w.1 x)) → (∀ c ∈ l, ∀ d, Below S c d → d ∉ D) →
        (l.foldl (S.deliver env f e) (v, D)).1 = l.foldl (S.deliver0 env f e) v ∧
        ∀ d ∈ (l.foldl (S.deliver env f e) (v, D)).2, d ∈ D ∨ ∃ c ∈ l, Below S c d := by
      intro l
      induction l with
      | nil => intro v D _ _ _; exact ⟨rfl, fun d hd => Or.inl hd⟩
      | cons c l ihl =>
        intro v D hnd hl hD
        have hnd' := List.nodup_cons.1 hnd
        have hc := mem_nestIn.1 (hl c (List.mem_cons_self ..))
        have hTc : TreeAt S c :=
          ⟨fun p hp => hT.1 p (Below.deeper hc.1 hc.2 hp),
           fun p q hp hq => hT.2 p q (Below.deeper hc.1 hc.2 hp) (Below.deeper hc.1 hc.2 hq)⟩
        obtain ⟨e1, e2⟩ := ih e v D c hc.2 hTc (hD c (List.mem_cons_self ..))
        have hpair : S.deliver env f e (v, D) c =
            (S.deliver0 env f e v c, (S.deliver env f e (v, D) c).2) := by rw [← e1]
        rw [List.foldl_cons, List.foldl_cons, hpair]
        obtain ⟨e3, e4⟩ := ihl (S.deliver0 env f e v c) (S.deliver env f e (v, D) c).2 hnd'.2
          (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')) (by
            intro c' hc' d hd hdD
            rcases e2 d hdD with h | h
            · exact hD c' (List.mem_cons_of_mem _ hc') d hd h
            · have hc'' := mem_nestIn.1 (hl c' (List.mem_cons_of_mem _ hc'))
              exact tree_disjoint h1 hx hT hc.1 hc''.1 hc.2 hc''.2
                (fun he => hnd'.1 (he ▸ hc')) _ d (Nat.lt_succ_self _) h hd)
        refine ⟨e3, fun d hd => ?_⟩
        rcases e4 d hd with h | ⟨c', hc', h⟩
        · rcases e2 d h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨c, List.mem_cons_self .., h⟩
        · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', h⟩
    have hnd : (S.nestIn x (w.1 x)).Nodup := (hT.1 x Below.self _).filter _
    obtain ⟨e1, e2⟩ := fold (S.nestIn x (w.1 x)) (S.exec env (S.send0 env f) x e w) (x :: D) hnd
      (fun _ h => h) (by
        intro c hc d hd hdD
        have hc' := mem_nestIn.1 hc
        rcases List.mem_cons.1 hdD with h | h
        · have h3 := hd.le h1 hc'.2
          have h4 := h1 x hx _ c hc'.1 hc'.2
          unfold Before at h4
          rw [h] at h3; omega
        · exact hD d (Below.deeper hc'.1 hc'.2 hd) h)
    simp only [hexec]
    refine ⟨e1, fun d hd => ?_⟩
    rcases e2 d hd with h | ⟨c, hc, h⟩
    · rcases List.mem_cons.1 h with h | h
      · exact Or.inr (h ▸ Below.self)
      · exact Or.inl h
    · have hc' := mem_nestIn.1 hc
      exact Or.inr (Below.deeper hc'.1 hc'.2 h)

/-- The two deliveries are the same for everybody who is addressed in the system. -/
theorem sendA_eq (h1 : Req1 S ord) (ht : ReceiverTree S) (env : Env) (f : Nat) {a : Nat}
    (ha : a ∈ S.ids) (y : Nat) (hy : S.Sends a y) (e : Ev) (w : World Out) :
    S.sendA env f y e w = S.send0 env f y e w := by
  unfold Sys.sendA Sys.send0
  split
  · next hyi => exact (deliver_tree h1 ht env f e w [] y hyi (ht a ha y hyi hy) (by simp)).1
  · rfl

/-! ### One step of the system -/

/-- The automata of the list react one after another. -/
def Sys.execAll (S : SysA Ev Env Out) (depth : Nat) (i : Input Ev Env) (l : List Nat)
    (w : World Out) : World Out :=
  l.foldl (fun w a => S.exec i.env (S.send0 i.env depth) a i.event w) w

theorem exec0_keep (h1 : Req1 S ord) (h2 : Req2 S ord) (env : Env) (f : Nat) {a b : Nat}
    (ha : a ∈ S.ids) (hb : ord.idxOf b < ord.idxOf a) (e : Ev) (w : World Out) :
    (S.exec env (S.send0 env f) a e w).1 b = w.1 b := by
  refine exec_keep S env (fun h => by rw [h] at hb; omega) (fun x hx e w => ?_) e w
  by_cases hxi : x ∈ S.ids
  · exact send0_keep h1 h2 env f (Nat.lt_trans hb (h2 a ha x hxi hx)) e w
  · unfold Sys.send0; rw [if_neg hxi]

theorem walk_prefix (nest : Nat → List Nat) (f : Nat) : ∀ (p : List Nat × List Nat) (a : Nat),
    ∃ N, (walk nest f p a).2 = p.2 ++ N := by
  induction f with
  | zero => intro p a; exact ⟨[], by simp [walk]⟩
  | succ f ih =>
    intro p a
    have fold : ∀ (l : List Nat) (p : List Nat × List Nat),
        ∃ N, (l.foldl (walk nest f) p).2 = p.2 ++ N := by
      intro l
      induction l with
      | nil => intro p; exact ⟨[], by simp⟩
      | cons c l ihl =>
        intro p
        obtain ⟨N1, e1⟩ := ih p c
        obtain ⟨N2, e2⟩ := ihl (walk nest f p c)
        exact ⟨N1 ++ N2, by rw [List.foldl_cons, e2, e1, List.append_assoc]⟩
    by_cases h : a ∈ p.1
    · exact ⟨[], by simp [walk, h]⟩
    · obtain ⟨N, e⟩ := fold (nest a) (a :: p.1, p.2)
      exact ⟨N ++ [a], by simp only [walk, h, if_false]; rw [e, List.append_assoc]⟩

theorem foldl_walk_prefix (nest : Nat → List Nat) (f : Nat) (l : List Nat) :
    ∀ p : List Nat × List Nat, ∃ N, (l.foldl (walk nest f) p).2 = p.2 ++ N := by
  induction l with
  | nil => intro p; exact ⟨[], by simp⟩
  | cons c l ih =>
    intro p
    obtain ⟨N1, e1⟩ := walk_prefix nest f p c
    obtain ⟨N2, e2⟩ := ih (walk nest f p c)
    exact ⟨N1 ++ N2, by rw [List.foldl_cons, e2, e1, List.append_assoc]⟩

/-- Sorted against the multiplication order. -/
abbrev Srt (ord l : List Nat) : Prop := l.Pairwise (fun a b => ord.idxOf b < ord.idxOf a)

theorem visitA_sync (h1 : Req1 S ord) (h2 : Req2 S ord) (ht : ReceiverTree S)
    (i : Input Ev Env) (depth : Nat) (σ0 : Config) (f : Nat) :
    ∀ (a : Nat) (D N : List Nat), a ∈ S.ids → (∀ u ∈ N, u ∈ S.ids) →
      Srt ord (walk (S.nest σ0) f (D, N) a).2 →
      S.visitA i depth f (S.execAll depth i N (σ0, []), D) a =
        (S.execAll depth i (walk (S.nest σ0) f (D, N) a).2 (σ0, []),
          (walk (S.nest σ0) f (D, N) a).1) ∧
      ∀ u ∈ (walk (S.nest σ0) f (D, N) a).2, u ∈ S.ids := by
  induction f with
  | zero => intro a D N _ hN _; exact ⟨rfl, hN⟩
  | succ f ih =>
    intro a D N ha hN hs
    have fold : ∀ (l : List Nat) (D N : List Nat), (∀ c ∈ l, c ∈ S.ids) → (∀ u ∈ N, u ∈ S.ids) →
        Srt ord (l.foldl (walk (S.nest σ0) f) (D, N)).2 →
        l.foldl (S.visitA i depth f) (S.execAll depth i N (σ0, []), D) =
          (S.execAll depth i (l.foldl (walk (S.nest σ0) f) (D, N)).2 (σ0, []),
            (l.foldl (walk (S.nest σ0) f) (D, N)).1) ∧
        ∀ u ∈ (l.foldl (walk (S.nest σ0) f) (D, N)).2, u ∈ S.ids := by
      intro l
      induction l with
      | nil => intro D N _ hN _; exact ⟨rfl, hN⟩
      | cons c l ihl =>
        intro D N hl hN hs
        rw [List.foldl_cons] at hs
        have hs1 : Srt ord (walk (S.nest σ0) f (D, N) c).2 := by
          obtain ⟨N', e⟩ := foldl_walk_prefix (S.nest σ0) f l (walk (S.nest σ0) f (D, N) c)
          rw [e] at hs; exact (List.pairwise_append.1 hs).1
        obtain ⟨e1, m1⟩ := ih c D N (hl c (List.mem_cons_self ..)) hN hs1
        rw [List.foldl_cons, List.foldl_cons, e1]
        exact ihl _ _ (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')) m1 hs
    by_cases hd : a ∈ D
    · simp only [walk, Sys.visitA, hd, if_true]; exact ⟨trivial, hN⟩
    · simp only [walk, hd, if_false] at hs ⊢
      obtain ⟨N', e⟩ := foldl_walk_prefix (S.nest σ0) f (S.nest σ0 a) (a :: D, N)
      have hsa := List.pairwise_append.1 hs
      -- nobody who already reacted could change the state of `a`
      have hσ : (S.execAll depth i N (σ0, [])).1 a = σ0 a := by
        refine foldl_keep a N (fun u hu w => ?_) _
        refine exec0_keep h1 h2 i.env depth (hN u hu) ?_ i.event w
        exact hsa.2.2 u (by rw [e]; simp [hu]) a (by simp)
      have hn : S.nest (S.execAll depth i N (σ0, [])).1 a = S.nest σ0 a := by
        simp [Sys.nest, hσ]
      obtain ⟨e1, m1⟩ := fold (S.nest σ0 a) (a :: D) N (fun c hc => (mem_nest.1 hc).2) hN hsa.1
      refine ⟨?_, ?_⟩
      · simp only [Sys.visitA, hd, if_false, hn, e1]
        congr 1
        rw [exec_congr S i.env a (fun y hy e w => sendA_eq h1 ht i.env depth ha y hy e w)]
        simp [Sys.execAll, List.foldl_append]
      · intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · exact m1 u hu
        · rw [List.mem_singleton.1 hu]; exact ha

open Classical in
/-- One step of the system: the automata active before the step react one after another in the
multiplication order read backwards. -/
theorem stepA_eq (hord : IsOrder S ord) (hroot : S.root ∈ S.ids) (h1 : Req1 S ord) (h2 : Req2 S ord)
    (h3 : Req3 S ord) (ht : ReceiverTree S) (depth : Nat) (hdepth : ord.length ≤ depth)
    (i : Input Ev Env) (σ : Config) :
    S.stepA depth i σ =
      S.execAll depth i (ord.reverse.filter (fun a => decide (Active S σ a))) (σ, []) := by
  have hv := visitOrder_eq S ord hord hroot h1 h3 depth hdepth σ
  have hs : Srt ord (walk (S.nest σ) depth ([], []) S.root).2 := by
    change Srt ord (S.visitOrder depth σ)
    rw [hv]
    exact (List.pairwise_reverse.2 (pairwise_idxOf ord hord.1)).filter _
  have h := (visitA_sync h1 h2 ht i depth σ depth S.root [] [] hroot (by simp) hs).1
  unfold Sys.stepA
  change (S.visitA i depth depth ((S.execAll depth i [] (σ, [])), []) S.root).1 = _
  rw [h, ← hv]
  rfl

end

end Fsm
