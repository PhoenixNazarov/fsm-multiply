import Concrete.Semantics
/-!
# Checker of equivalence and its correctness

The checker gets a finite set of pairs (states of the first system, states of the second system).  It
checks that the start pair is in the set and that from every pair, on every event and for all values of the
conditions, both systems give the same outputs and come to a pair of the set.  Then the outputs are equal on
all finite words (`sound`).

Values of the conditions.  With `n` conditions there are `2^n` valuations, but one step reads only a few
conditions.  `stepT` is the same step written as a decision tree: a node asks for the value of one condition.
The checker walks over all branches of the tree.  `eval_stepT` proves that for every valuation the branch
chosen by it gives exactly `step`, so conditions that are not asked cannot influence the step.
-/

namespace Concrete

/-! ## Decision trees -/

/-- A computation that may ask for the value of a condition. -/
inductive Tree (α : Type) where
  | ret (a : α)
  | ask (c : Nat) (next : Bool → Tree α)

namespace Tree

/-- The result for the given values of the conditions. -/
def eval {α : Type} (v : Valuation) : Tree α → α
  | ret a => a
  | ask c k => eval v (k (v c))

def bind {α β : Type} (f : α → Tree β) : Tree α → Tree β
  | ret a => f a
  | ask c k => ask c fun b => bind f (k b)

theorem eval_bind {α β : Type} (v : Valuation) (f : α → Tree β) (t : Tree α) :
    (t.bind f).eval v = (f (t.eval v)).eval v := by
  induction t with
  | ret a => rfl
  | ask c k ih => exact ih (v c)

def known (c : Nat) : List (Nat × Bool) → Option Bool
  | [] => none
  | (x, b) :: r => match Nat.beq c x with
    | true => some b
    | false => known c r

/-- `p` holds for the results on all branches; `r` = the answers given above in the tree. -/
def forAll {α : Type} (p : α → Bool) : Tree α → List (Nat × Bool) → Bool
  | ret a, _ => p a
  | ask c k, r => match known c r with
    | some b => forAll p (k b) r
    | none => match forAll p (k true) ((c, true) :: r) with
      | true => forAll p (k false) ((c, false) :: r)
      | false => false

def Agrees (v : Valuation) (r : List (Nat × Bool)) : Prop := ∀ c b, known c r = some b → v c = b

theorem agrees_cons {v : Valuation} {r : List (Nat × Bool)} (h : Agrees v r) (c : Nat) :
    Agrees v ((c, v c) :: r) := by
  intro x b hx
  unfold known at hx
  split at hx
  · next e => cases hx; rw [Nat.eq_of_beq_eq_true e]
  · exact h x b hx

theorem forAll_sound {α : Type} (p : α → Bool) (v : Valuation) (t : Tree α) :
    ∀ r, forAll p t r = true → Agrees v r → p (t.eval v) = true := by
  induction t with
  | ret a => intro r h _; exact h
  | ask c k ih =>
    intro r h hv
    unfold forAll at h
    split at h
    · next b hb =>
      have := ih b r h hv
      rw [← hv c b hb] at this
      exact this
    · split at h
      · next h1 =>
        have hc := agrees_cons hv c
        cases hvc : v c with
        | true => rw [hvc] at hc; have := ih true _ h1 hc; simpa [eval, hvc] using this
        | false => rw [hvc] at hc; have := ih false _ h hc; simpa [eval, hvc] using this
      · cases h

end Tree

open Tree

/-! ## The step as a decision tree: a copy of the functions of `Semantics.lean` -/

def holdsT (S : System) (A : Automaton) (st : List Nat) (g : Nat) : Tree Bool :=
  match kindOf g A.events with
  | none => ret true
  | some .env => match Nat.beq (g % 2) 0 with
    | true => ask (g / 2) fun b => ret b
    | false => ask (g / 2) fun b => ret (!b)
  | some (.auto a) => match indexOf a S with
    | none => ret true
    | some _ => ret false
  | some (.state a s eq) => match indexOf a S with
    | none => ret true
    | some j => match eq with
      | true => ret (Nat.beq (stateAt st j) s)
      | false => ret (!(Nat.beq (stateAt st j) s))

def holdsAllT (S : System) (A : Automaton) (st : List Nat) : List Nat → Tree Bool
  | [] => ret true
  | g :: gs => (holdsT S A st g).bind fun b => match b with
    | true => holdsAllT S A st gs
    | false => ret false

def firstEnabledT (S : System) (A : Automaton) (st : List Nat) : List Trans → Tree (Option Trans)
  | [] => ret none
  | t :: ts => (holdsAllT S A st t.guard).bind fun b => match b with
    | true => ret (some t)
    | false => firstEnabledT S A st ts

def loopT {α : Type} (f : Cfg → α → Tree (Option Cfg)) : Cfg → List α → Tree (Option Cfg)
  | c, [] => ret (some c)
  | c, x :: xs => (f c x).bind fun r => match r with
    | none => ret none
    | some c' => loopT f c' xs

def fireT (S : System) (deliver : Nat → Nat → Cfg → Tree (Option Cfg))
    (i e : Nat) (c : Cfg) : Tree (Option Cfg) :=
  let A := automatonAt S i
  (firstEnabledT S A c.st (candidates e (current S c.st i).trans)).bind fun r => match r with
  | none => ret (some c)
  | some t =>
    let emit (c : Cfg) (o : Nat) : Tree (Option Cfg) :=
      match kindOf o A.events with
      | none => ret (some c)
      | some (.auto a) => match indexOf a S with
        | none => ret (some { c with out := c.out ++ [o] })
        | some j => (deliver j o { c with seen := [] }).bind fun r => match r with
          | none => ret none
          | some c' => ret (some { c' with seen := c.seen })
      | some _ => ret (some { c with out := c.out ++ [o] })
    loopT emit { c with st := setAt c.st i t.to } (t.out ++ (findState t.to A.states).enter)

def deliverT (S : System) : Nat → Nat → Nat → Cfg → Tree (Option Cfg)
  | 0, _, _, _ => ret none
  | n + 1, i, e, c =>
    match memb i c.seen with
    | true => ret (some c)
    | false =>
      let before := current S c.st i
      (fireT S (deliverT S n) i e { c with seen := i :: c.seen }).bind fun r => match r with
      | none => ret none
      | some c' => loopT (fun c a => forId S a (ret (some c)) fun j => deliverT S n j e c) c' before.nested

def reactT (S : System) : Nat → Nat → Nat → Cfg → Tree (Option Cfg)
  | 0, _, _, _ => ret none
  | n + 1, i, e, c =>
    match memb i c.seen with
    | true => ret (some c)
    | false =>
      (loopT (fun c a => forId S a (ret (some c)) fun j => reactT S n j e c)
          { c with seen := i :: c.seen } (current S c.st i).nested).bind fun r => match r with
      | none => ret none
      | some c' => fireT S (deliverT S n) i e c'

def stepT (S : System) (fuel : Nat) (st : List Nat) (e : Nat) : Tree (Option (List Nat × List Nat)) :=
  match root e S with
  | none => ret (some (st, []))
  | some i => (reactT S fuel i e ⟨st, [], []⟩).bind fun r => match r with
    | none => ret none
    | some c => ret (some (c.st, c.out))

/-! ## For every valuation the tree gives the step of the reference semantics -/

theorem eval_holdsT (S : System) (v : Valuation) (A : Automaton) (st : List Nat) (g : Nat) :
    (holdsT S A st g).eval v = holds S v A st g := by
  unfold holdsT holds
  cases kindOf g A.events with
  | none => rfl
  | some k => cases k with
    | env => cases Nat.beq (g % 2) 0 <;> rfl
    | auto a => cases h : indexOf a S <;> simp only [h] <;> rfl
    | state a s eq => cases h : indexOf a S <;> cases eq <;> simp only [h] <;> rfl

theorem eval_holdsAllT (S : System) (v : Valuation) (A : Automaton) (st : List Nat) (gs : List Nat) :
    (holdsAllT S A st gs).eval v = holdsAll S v A st gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    unfold holdsAllT holdsAll
    rw [eval_bind, eval_holdsT]
    cases holds S v A st g with
    | true => simpa using ih
    | false => rfl

theorem eval_firstEnabledT (S : System) (v : Valuation) (A : Automaton) (st : List Nat) (ts : List Trans) :
    (firstEnabledT S A st ts).eval v = firstEnabled S v A st ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold firstEnabledT firstEnabled
    rw [eval_bind, eval_holdsAllT]
    cases holdsAll S v A st t.guard with
    | true => rfl
    | false => exact ih

theorem eval_loopT {α : Type} (v : Valuation) (f : Cfg → α → Tree (Option Cfg)) (g : Cfg → α → Option Cfg)
    (h : ∀ c x, (f c x).eval v = g c x) (xs : List α) :
    ∀ c, (loopT f c xs).eval v = loop g c xs := by
  induction xs with
  | nil => intro c; rfl
  | cons x xs ih =>
    intro c
    unfold loopT loop
    rw [eval_bind, h]
    cases g c x with
    | none => rfl
    | some c' => exact ih c'

theorem eval_fireT (S : System) (v : Valuation) (d : Nat → Nat → Cfg → Tree (Option Cfg))
    (d' : Nat → Nat → Cfg → Option Cfg) (h : ∀ i e c, (d i e c).eval v = d' i e c) (i e : Nat) (c : Cfg) :
    (fireT S d i e c).eval v = fire S v d' i e c := by
  unfold fireT fire
  simp only [eval_bind, eval_firstEnabledT]
  cases firstEnabled S v (automatonAt S i) c.st (candidates e (current S c.st i).trans) with
  | none => rfl
  | some t =>
    apply eval_loopT
    intro c o
    cases kindOf o (automatonAt S i).events with
    | none => rfl
    | some k => cases k with
      | env => rfl
      | state => rfl
      | auto a =>
        cases ha : indexOf a S with
        | none => simp only [ha]; rfl
        | some j =>
          simp only [ha, eval_bind, h]
          cases d' j o { c with seen := [] } <;> rfl

/-- Passing an event to a nested automaton: the same function in both forms. -/
theorem eval_nested (S : System) (v : Valuation) (e : Nat) (f : Nat → Nat → Cfg → Tree (Option Cfg))
    (g : Nat → Nat → Cfg → Option Cfg) (h : ∀ i e c, (f i e c).eval v = g i e c) (c : Cfg) (a : Nat) :
    Tree.eval v (forId S a (ret (some c)) fun j => f j e c) = forId S a (some c) fun j => g j e c := by
  unfold forId
  cases indexOf a S with
  | none => rfl
  | some j => exact h j e c

theorem eval_deliverT (S : System) (v : Valuation) (n : Nat) :
    ∀ i e c, (deliverT S n i e c).eval v = deliver S v n i e c := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro i e c
    unfold deliverT deliver
    cases memb i c.seen with
    | true => rfl
    | false =>
      simp only [eval_bind, eval_fireT S v _ _ ih]
      cases fire S v (deliver S v n) i e { c with seen := i :: c.seen } with
      | none => rfl
      | some c' => exact eval_loopT v _ _ (eval_nested S v e _ _ ih) _ _

theorem eval_reactT (S : System) (v : Valuation) (n : Nat) :
    ∀ i e c, (reactT S n i e c).eval v = react S v n i e c := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro i e c
    unfold reactT react
    cases memb i c.seen with
    | true => rfl
    | false =>
      simp only [eval_bind, eval_loopT v _ _ (eval_nested S v e _ _ ih)]
      generalize loop _ _ _ = r
      cases r with
      | none => rfl
      | some c' => exact eval_fireT S v _ _ (eval_deliverT S v n) _ _ _

theorem eval_stepT (S : System) (v : Valuation) (fuel : Nat) (st : List Nat) (e : Nat) :
    (stepT S fuel st e).eval v = step S fuel st (e, v) := by
  unfold stepT step
  cases root e S with
  | none => rfl
  | some i =>
    simp only [eval_bind, eval_reactT]
    cases react S v fuel i e ⟨st, [], []⟩ <;> rfl

/-! ## The checker -/

/-- A pair: states of the first system, states of the second system. -/
abbrev Pair := List Nat × List Nat

def sameList : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => match Nat.beq x y with
    | true => sameList xs ys
    | false => false
  | _, _ => false

def pairIn (s p : List Nat) : List Pair → Bool
  | [] => false
  | (s', p') :: r => match sameList p p' with
    | true => match sameList s s' with
      | true => true
      | false => pairIn s p r
    | false => pairIn s p r

/-- Both steps have finished, the outputs are equal, the new pair is in the set. -/
def good (R : List Pair) : Option (List Nat × List Nat) × Option (List Nat × List Nat) → Bool
  | (some (s, o), some (p, o')) => match sameList o o' with
    | true => pairIn s p R
    | false => false
  | _ => false

def checkStep (S P : System) (fuel : Nat) (R : List Pair) (x : Pair) (e : Nat) : Bool :=
  ((stepT S fuel x.1 e).bind fun a => (stepT P fuel x.2 e).bind fun b => ret (a, b)).forAll (good R) []

def allOf {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => match p x with
    | true => allOf p xs
    | false => false

/-- From every pair of `xs`, on every event of `es`, both systems give equal outputs and stay in `R`. -/
def closedOn (S P : System) (fuel : Nat) (es : List Nat) (R xs : List Pair) : Bool :=
  allOf (fun x => allOf (fun e => checkStep S P fuel R x e) es) xs

def subset (xs ys : List Nat) : Bool := allOf (fun x => memb x ys) xs

/-- The ids that the automata declare as environment events. -/
def envEvents (S : System) : List Nat :=
  S.flatMap fun A => A.events.filterMap fun (e, k) => match k with
    | .env => some e
    | _ => none

/-- The whole check: the start pair is in `R` and `R` is closed. -/
def check (S P : System) (fuel : Nat) (es : List Nat) (R : List Pair) : Bool :=
  match pairIn (startStates S) (startStates P) R with
  | true => closedOn S P fuel es R R
  | false => false

/-- `check` for the events `es` that have all environment events of both systems. -/
def checkAll (S P : System) (fuel : Nat) (es : List Nat) (R : List Pair) : Bool :=
  match subset (envEvents S) es, subset (envEvents P) es with
  | true, true => check S P fuel es R
  | _, _ => false

/-! ## Correctness of the checker -/

theorem eq_of_sameList : ∀ {xs ys : List Nat}, sameList xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [sameList] at h
  | _ :: _, [], h => by simp [sameList] at h
  | x :: xs, y :: ys, h => by
    unfold sameList at h
    split at h
    · next e => rw [Nat.eq_of_beq_eq_true e, eq_of_sameList h]
    · cases h

theorem mem_of_pairIn {s p : List Nat} {R : List Pair} (h : pairIn s p R = true) : (s, p) ∈ R := by
  induction R with
  | nil => cases h
  | cons x r ih =>
    obtain ⟨s', p'⟩ := x
    unfold pairIn at h
    split at h
    · next e =>
      split at h
      · next e' => rw [eq_of_sameList e, eq_of_sameList e']; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_of_mem _ (ih h)

theorem of_allOf {α : Type} {p : α → Bool} {xs : List α} (h : allOf p xs = true) : ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    unfold allOf at h
    split at h
    · next hy =>
      intro x hx
      cases hx with
      | head => exact hy
      | tail _ hx => exact ih h x hx
    · cases h

theorem of_checkStep {S P : System} {fuel : Nat} {R : List Pair} {x : Pair} {e : Nat}
    (h : checkStep S P fuel R x e = true) (v : Valuation) :
    ∃ s p o, step S fuel x.1 (e, v) = some (s, o) ∧ step P fuel x.2 (e, v) = some (p, o) ∧ (s, p) ∈ R := by
  have := forAll_sound _ v _ _ h (by intro c b hc; cases hc)
  rw [eval_bind, eval_bind, eval_stepT, eval_stepT] at this
  simp only [eval] at this
  unfold good at this
  split at this
  · next s o p o' heq =>
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only at h1 h2
    split at this
    · next ho => exact ⟨s, p, o, h1, by rw [h2, eq_of_sameList ho], mem_of_pairIn this⟩
    · cases this
  · cases this

theorem env_of_kindOf {e : Nat} {l : List (Nat × Kind)} (h : kindOf e l = some .env) : (e, Kind.env) ∈ l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨x, k⟩ := a
    unfold kindOf at h
    split at h
    · next he => cases h; rw [Nat.eq_of_beq_eq_true he]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- An event that no automaton declares as an environment event goes to nobody. -/
theorem root_none {e : Nat} {S : System} (h : e ∉ envEvents S) : root e S = none := by
  induction S with
  | nil => rfl
  | cons A S ih =>
    simp only [envEvents, List.flatMap_cons, List.mem_append, not_or] at h
    unfold root
    split
    · next hk => exact (h.1 (List.mem_filterMap.mpr ⟨(e, Kind.env), env_of_kindOf hk, rfl⟩)).elim
    · rw [ih h.2]

theorem mem_of_memb {x : Nat} {ys : List Nat} (h : memb x ys = true) : x ∈ ys := by
  induction ys with
  | nil => cases h
  | cons y ys ih =>
    unfold memb at h
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · rw [Nat.eq_of_beq_eq_true h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- An event from the list `es`, or an event unknown to both systems. -/
def Allowed (S P : System) (es : List Nat) (e : Nat) : Prop :=
  e ∈ es ∨ (e ∉ envEvents S ∧ e ∉ envEvents P)

/-- A closed set of pairs gives equal outputs on all words: induction on the word. -/
theorem closed_run {S P : System} {fuel : Nat} {es : List Nat} {R : List Pair}
    (h : closedOn S P fuel es R R = true) (w : List Letter) :
    ∀ x ∈ R, (∀ l ∈ w, Allowed S P es l.1) →
      ∃ outs, run S fuel x.1 w = some outs ∧ run P fuel x.2 w = some outs := by
  induction w with
  | nil => intro x _ _; exact ⟨[], rfl, rfl⟩
  | cons l w ih =>
    intro x hx hw
    have hw' := fun l' h' => hw l' (List.mem_cons_of_mem _ h')
    rcases hw l List.mem_cons_self with hl | ⟨hS, hP⟩
    · obtain ⟨s, p, o, h1, h2, h3⟩ := of_checkStep (of_allOf (of_allOf h x hx) l.1 hl) l.2
      obtain ⟨outs, h4, h5⟩ := ih (s, p) h3 hw'
      exact ⟨o :: outs, by simp only [run, h1, h4], by simp only [run, h2, h5]⟩
    · obtain ⟨outs, h4, h5⟩ := ih x hx hw'
      exact ⟨[] :: outs, by simp only [run, step, root_none hS, h4],
        by simp only [run, step, root_none hP, h5]⟩

/-! ### More fuel does not change a finished computation -/

theorem loop_mono {α : Type} {f g : Cfg → α → Option Cfg} (h : ∀ c x r, f c x = some r → g c x = some r)
    (xs : List α) : ∀ c r, loop f c xs = some r → loop g c xs = some r := by
  induction xs with
  | nil => intro c r hr; exact hr
  | cons x xs ih =>
    intro c r hr
    unfold loop at hr ⊢
    split at hr
    · cases hr
    · next c' hc => rw [h _ _ _ hc]; exact ih _ _ hr

theorem fire_mono {S : System} {v : Valuation} {d d' : Nat → Nat → Cfg → Option Cfg}
    (h : ∀ i e c r, d i e c = some r → d' i e c = some r) (i e : Nat) (c r : Cfg)
    (hr : fire S v d i e c = some r) : fire S v d' i e c = some r := by
  unfold fire at hr ⊢
  simp only at hr ⊢
  cases ht : firstEnabled S v (automatonAt S i) c.st (candidates e (current S c.st i).trans) with
  | none => rw [ht] at hr; exact hr
  | some t =>
    rw [ht] at hr
    refine loop_mono ?_ _ _ _ hr
    intro c o r hr
    cases hk : kindOf o (automatonAt S i).events with
    | none => rw [hk] at hr; exact hr
    | some k =>
      rw [hk] at hr
      cases k with
      | env => exact hr
      | state => exact hr
      | auto a =>
        cases ha : indexOf a S with
        | none => simp only [ha] at hr ⊢; exact hr
        | some j =>
          simp only [ha] at hr ⊢
          cases hd : d j o { c with seen := [] } with
          | none => rw [hd] at hr; cases hr
          | some c' => rw [hd] at hr; rw [h _ _ _ _ hd]; exact hr

theorem forId_mono {S : System} {f g : Nat → Nat → Cfg → Option Cfg}
    (h : ∀ i e c r, f i e c = some r → g i e c = some r) (e : Nat) (c : Cfg) (a : Nat) (r : Cfg)
    (hr : forId S a (some c) (fun j => f j e c) = some r) : forId S a (some c) (fun j => g j e c) = some r := by
  unfold forId at hr ⊢
  cases ha : indexOf a S with
  | none => rw [ha] at hr; exact hr
  | some j => rw [ha] at hr; exact h _ _ _ _ hr

theorem deliver_mono {S : System} {v : Valuation} (n : Nat) :
    ∀ i e c r, deliver S v n i e c = some r → deliver S v (n + 1) i e c = some r := by
  induction n with
  | zero => intro i e c r h; cases h
  | succ n ih =>
    intro i e c r h
    rw [deliver] at h ⊢
    cases hm : memb i c.seen with
    | true => rw [hm] at h; exact h
    | false =>
      simp only [hm] at h ⊢
      cases hf : fire S v (deliver S v n) i e { c with seen := i :: c.seen } with
      | none => rw [hf] at h; cases h
      | some c' =>
        rw [hf] at h
        rw [fire_mono ih _ _ _ _ hf]
        exact loop_mono (forId_mono ih e) _ _ _ h

theorem react_mono {S : System} {v : Valuation} (n : Nat) :
    ∀ i e c r, react S v n i e c = some r → react S v (n + 1) i e c = some r := by
  induction n with
  | zero => intro i e c r h; cases h
  | succ n ih =>
    intro i e c r h
    rw [react] at h ⊢
    cases hm : memb i c.seen with
    | true => rw [hm] at h; exact h
    | false =>
      simp only [hm] at h ⊢
      split at h
      · cases h
      · next c' hl =>
        rw [loop_mono (forId_mono ih e) _ _ _ hl]
        exact fire_mono (deliver_mono n) _ _ _ _ h

theorem run_mono {S : System} {n : Nat} (w : List Letter) :
    ∀ st r, run S n st w = some r → run S (n + 1) st w = some r := by
  induction w with
  | nil => intro st r h; exact h
  | cons l w ih =>
    intro st r h
    have hs : ∀ q, step S n st l = some q → step S (n + 1) st l = some q := by
      intro q hq
      unfold step at hq ⊢
      cases hroot : root l.1 S with
      | none => rw [hroot] at hq; exact hq
      | some i =>
        simp only [hroot] at hq ⊢
        cases hc : react S l.2 n i l.1 ⟨st, [], []⟩ with
        | none => rw [hc] at hq; cases hq
        | some c => rw [hc] at hq; rw [react_mono n _ _ _ _ hc]; exact hq
    unfold run at h ⊢
    cases hq : step S n st l with
    | none => rw [hq] at h; cases h
    | some q =>
      rw [hs q hq]
      simp only [hq] at h ⊢
      cases hr : run S n q.1 w with
      | none => rw [hr] at h; cases h
      | some outs => rw [hr] at h; rw [ih _ _ hr]; exact h

/-- If the fuel was enough, more fuel gives the same outputs. -/
theorem outputs_fuel {S : System} {n m : Nat} {w : List Letter} {r : List (List Nat)}
    (h : outputs S n w = some r) (hm : n ≤ m) : outputs S m w = some r := by
  induction hm with
  | refl => exact h
  | step _ ih => exact run_mono w _ _ ih

/-! ### The main theorems -/

/-- **Correctness of the checker.**  If the check succeeds, then on every finite word over the events `es`
(and events unknown to both systems), with arbitrary values of all conditions at every step, both systems
work without running out of fuel and give the same outputs at every step. -/
theorem sound_on {S P : System} {n : Nat} {es : List Nat} {R : List Pair} (h : check S P n es R = true)
    (w : List Letter) (hw : ∀ l ∈ w, Allowed S P es l.1) :
    ∃ outs, ∀ fuel, n ≤ fuel → outputs S fuel w = some outs ∧ outputs P fuel w = some outs := by
  unfold check at h
  split at h
  · next h0 =>
    obtain ⟨outs, h1, h2⟩ := closed_run h w _ (mem_of_pairIn h0) hw
    exact ⟨outs, fun fuel hf => ⟨outputs_fuel h1 hf, outputs_fuel h2 hf⟩⟩
  · cases h

/-- **Correctness of the checker for all words**: the events are arbitrary numbers, also unknown ones. -/
theorem sound {S P : System} {n : Nat} {es : List Nat} {R : List Pair} (h : checkAll S P n es R = true)
    (w : List Letter) :
    ∃ outs, ∀ fuel, n ≤ fuel → outputs S fuel w = some outs ∧ outputs P fuel w = some outs := by
  unfold checkAll at h
  split at h
  · next hS hP =>
    refine sound_on h w fun l _ => ?_
    by_cases hl : l.1 ∈ es
    · exact .inl hl
    · exact .inr ⟨fun hm => hl (mem_of_memb (of_allOf hS _ hm)), fun hm => hl (mem_of_memb (of_allOf hP _ hm))⟩
  · cases h

/-! ### Checking by blocks

The kernel keeps everything it has computed until the end of a theorem.  For a large system the pairs are
split into blocks; every block is checked as a separate lemma, so the memory is released. -/

theorem allOf_of {α : Type} {p : α → Bool} {xs : List α} (h : ∀ x ∈ xs, p x = true) : allOf p xs = true := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold allOf
    rw [h y List.mem_cons_self]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- The block number `i` of `size` pairs. -/
def block (S P : System) (fuel : Nat) (es : List Nat) (R : List Pair) (size i : Nat) : Bool :=
  closedOn S P fuel es R ((R.drop (size * i)).take size)

inductive Below (p : Nat → Bool) : Nat → Prop where
  | zero : Below p 0
  | succ {n : Nat} : Below p n → p n = true → Below p (n + 1)

theorem Below.get {p : Nat → Bool} {n : Nat} (h : Below p n) : ∀ i, i < n → p i = true := by
  induction h with
  | zero => intro i hi; cases hi
  | succ _ hp ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact ih i h
    · exact h ▸ hp

theorem Below.append {p : Nat → Bool} {k n : Nat} (h1 : Below p k) (h2 : Below (fun i => p (k + i)) n) :
    Below p (k + n) := by
  induction h2 with
  | zero => exact h1
  | succ _ hp ih => exact .succ ih hp

/-- Checks the blocks one by one, each in its own lemma. -/
macro "check_blocks" : tactic =>
  `(tactic| repeat (first | exact Below.zero | refine Below.succ ?_ (by decide +kernel)))

theorem check_of_blocks {S P : System} {fuel : Nat} {es : List Nat} {R : List Pair} {size n : Nat}
    (h0 : pairIn (startStates S) (startStates P) R = true) (hn : R.length ≤ size * n) (hs : 0 < size)
    (h : Below (block S P fuel es R size) n) : check S P fuel es R = true := by
  unfold check
  rw [h0]
  refine allOf_of fun x hx => ?_
  obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hx
  have hi : k / size < n := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hk hn)
  refine of_allOf (h.get _ hi) x (List.mem_iff_getElem.mpr ⟨k % size, ?_, ?_⟩)
  · have := Nat.div_add_mod k size
    have := Nat.mod_lt k hs
    simp only [List.length_take, List.length_drop]
    omega
  · simp only [List.getElem_take, List.getElem_drop, Nat.div_add_mod, hxk]

end Concrete
