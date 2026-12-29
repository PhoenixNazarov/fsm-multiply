/-
Definitions of stage 3: the general case that covers the slot machine of the paper.

What is new compared with `AddrBasic.lean`:
* SEVERAL ENTRIES. An external event `e` goes to the automaton `entry e` (in Kotlin: the first automaton
  that declares `e` as an environment event). It can be a separate root or a nested automaton
  that gets the event directly. If `entry e = none`, nothing happens. The field `root` of the system is
  not used here;
* SHARED NESTING UNDER A RECEIVER. One delivery of an addressed event visits every automaton at most
  once (the set `delivered` of Kotlin), and an automaton may be nested in many places. A
  delivery to an automaton outside of the product gives back the new set of visited automata;
* MUTUAL FIRST PAIR. The first two automata of the order may address events to each other. The
  first multiplication takes both original automata together (`OpenF.pair`).

The system is the same as in `AddrBasic.lean` (`Sys.visitA`, `Sys.deliver`), only the visit begins at the entry.
-/
import FsmProduct.AddrMain

namespace Fsm

variable {Ev Env Out : Type}

/-! ### The system -/

/-- The same system, visited from `r`. -/
def Sys.at (S : SysA Ev Env Out) (r : Nat) : SysA Ev Env Out := { S with root := r }

/-- One step of a system with several entries (`execute` of Kotlin). -/
def Sys.stepF (S : SysA Ev Env Out) (entry : Ev → Option Nat) (depth : Nat) (i : Input Ev Env)
    (σ : Config) : World Out :=
  match entry i.event with
  | none   => (σ, [])
  | some r => (S.at r).stepA depth i σ

def Sys.runF (S : SysA Ev Env Out) (entry : Ev → Option Nat) (depth : Nat) :
    List (Input Ev Env) → Config → List (World Out)
  | [],     _ => []
  | i :: w, σ => let r := S.stepF entry depth i σ; r :: S.runF entry depth w r.1

/-! ### Programs of joint reactions -/

/-- As `Prog`, but `send s y e D k` also says which automata were already visited in this
delivery (`D`), and the work goes on with the new set: `k D'`. -/
inductive ProgF (Ev Out St : Type) where
  | ret  (s : St)
  | out  (z : Out) (k : ProgF Ev Out St)
  | ask  (k : Config → ProgF Ev Out St)
  | send (s : St) (y : Nat) (e : Ev) (D : List Nat) (k : List Nat → ProgF Ev Out St)

/-- The actions `l`, when the product is in `s`. An addressed event begins a new delivery. -/
def ProgF.acts {St : Type} (s : St) : List (Act Ev Out) → ProgF Ev Out St → ProgF Ev Out St
  | [],             k => k
  | .out z :: l,    k => .out z (acts s l k)
  | .send y e :: l, k => .send s y e [] (fun _ => acts s l k)

/-- The event `e` goes on to the automata `cs`, one after another, in the same delivery. -/
def ProgF.sendAll {St : Type} (s : St) (e : Ev) :
    List Nat → List Nat → (List Nat → ProgF Ev Out St) → ProgF Ev Out St
  | [],      D, k => k D
  | c :: cs, D, k => .send s c e D (fun D' => sendAll s e cs D' k)

/-- An open automaton. `pend r s` : automata outside of the product that are active when the
external event comes to `r`. `react s r i` : the joint reaction on `i` that comes to `r`. -/
structure OpenF (Ev Env Out : Type) where
  State : Type
  start : State
  ids   : List Nat
  view  : State → Config → Config
  pend  : Nat → State → List Nat
  react : State → Nat → Input Ev Env → ProgF Ev Out State

/-! ### The first multiplication: two original automata together -/

section Pair
variable (a b : Nat) (ma mb : AutA Ev Env Out) (env : Env)

abbrev PairK (Ev Out : Type) := Nat × Nat → List Nat → ProgF Ev Out (Nat × Nat)
/-- A way to deliver: to whom, event, visited, states of the pair, what to do next. -/
abbrev PairDel (Ev Out : Type) :=
  Nat → Ev → List Nat → Nat × Nat → PairK Ev Out → ProgF Ev Out (Nat × Nat)

def pairView (s : Nat × Nat) (ext : Config) : Config := upd (upd ext a s.1) b s.2

/-- The actions of a member of the pair; `dl` delivers addressed events. -/
def pairActs (dl : PairDel Ev Out) :
    List (Act Ev Out) → Nat × Nat → (Nat × Nat → ProgF Ev Out (Nat × Nat)) → ProgF Ev Out (Nat × Nat)
  | [],             s, k => k s
  | .out z :: l,    s, k => .out z (pairActs dl l s k)
  | .send y e :: l, s, k => dl y e [] s (fun s' _ => pairActs dl l s' k)

/-- Member `y` of the pair reacts on `e`. -/
def pairExec (dl : PairDel Ev Out) (y : Nat) (e : Ev) (s : Nat × Nat)
    (k : Nat × Nat → ProgF Ev Out (Nat × Nat)) : ProgF Ev Out (Nat × Nat) :=
  .ask fun ext =>
    match (if y = a then ma else mb).find ⟨e, env⟩ (if y = a then s.1 else s.2) (pairView a b s ext) with
    | none   => k s
    | some t => pairActs dl t.outputs (if y = a then (t.target, s.2) else (s.1, t.target)) k

def pairAll (dl : PairDel Ev Out) (e : Ev) :
    List Nat → List Nat → Nat × Nat → PairK Ev Out → ProgF Ev Out (Nat × Nat)
  | [],      D, s, k => k s D
  | c :: cs, D, s, k => dl c e D s (fun s' D' => pairAll dl e cs D' s' k)

/-- Delivery of an addressed event. A member of the pair reacts at once, then the automata
nested in its old state get the event; an event to anybody else stays open. The first
argument bounds the length of a chain of events inside the pair. -/
def pairDel : Nat → PairDel Ev Out
  | 0,     y, e, D, s, k => if y = a ∨ y = b then k s D else .send s y e D (fun D' => k s D')
  | f + 1, y, e, D, s, k =>
    if y = a ∨ y = b then
      if y ∈ D then k s D
      else pairExec a b ma mb env (pairDel f) y e s fun s' =>
        pairAll (pairDel f) e ((if y = a then ma.nested s.1 else mb.nested s.2)) (y :: D) s' k
    else .send s y e D (fun D' => k s D')

/-- Who is active outside of `a`, when the external event comes to `r`. -/
def pendFirst (r : Nat) (s : Nat) : List Nat := if r = a then ma.nested s else [r]

end Pair

/-- P(2): the product of the first two original automata. On an external event `b` reacts first (if it is the
entry, or `a` is the entry and `b` is nested in its state), then `a` (if it is the entry). -/
def OpenF.pair (depth : Nat) (a b : Nat) (ma mb : AutA Ev Env Out) : OpenF Ev Env Out where
  State := Nat × Nat
  start := (ma.start, mb.start)
  ids   := [a, b]
  view  := pairView a b
  pend  := fun r s =>
    if b ∈ pendFirst a ma r s.1 then
      (pendFirst a ma r s.1 ++ mb.nested s.2).filter (fun c => decide (c ∉ [a, b]))
    else pendFirst a ma r s.1
  react := fun s r i =>
    let dl := pairDel a b ma mb i.env depth
    let first := fun s' => if r = a then pairExec a b ma mb i.env dl a i.event s' .ret else .ret s'
    if b ∈ pendFirst a ma r s.1 then pairExec a b ma mb i.env dl b i.event s first else first s

/-! ### Next multiplications -/

/-- The new automaton `x` in state `q` reacts, while the old product is in `p`. -/
def OpenF.reactNew (P : OpenF Ev Env Out) (x : Nat) (m : AutA Ev Env Out) (i : Input Ev Env)
    (p : P.State) (q : Nat) (k : Nat → ProgF Ev Out (P.State × Nat)) : ProgF Ev Out (P.State × Nat) :=
  .ask fun ext =>
    match m.find i q (P.view p (upd ext x q)) with
    | none   => k q
    | some t => .acts (p, t.target) t.outputs (k t.target)

/-- Multiply `x` into a joint reaction of `P` (see `OpenA.join`). -/
def OpenF.join (P : OpenF Ev Env Out) (x : Nat) (m : AutA Ev Env Out) (env : Env) :
    ProgF Ev Out P.State → Nat → ProgF Ev Out (P.State × Nat)
  | .ret s,          q => .ret (s, q)
  | .out z k,        q => .out z (P.join x m env k q)
  | .ask k,          q => .ask fun ext => P.join x m env (k (upd ext x q)) q
  | .send s y e D k, q =>
    if y = x then
      if x ∈ D then P.join x m env (k D) q
      else P.reactNew x m ⟨e, env⟩ s q fun q' =>
        .sendAll (s, q') e (m.nested q) (x :: D) (fun D' => P.join x m env (k D') q')
    else .send (s, q) y e D (fun D' => P.join x m env (k D') q)

/-- Pairwise product `P * m`. The automaton multiplied later reacts first, if it is active. -/
def OpenF.mul (P : OpenF Ev Env Out) (x : Nat) (m : AutA Ev Env Out) : OpenF Ev Env Out where
  State := P.State × Nat
  start := (P.start, m.start)
  ids   := P.ids ++ [x]
  view  := fun s ext => P.view s.1 (upd ext x s.2)
  pend  := fun r s =>
    if x ∈ P.pend r s.1 then
      (P.pend r s.1 ++ m.nested s.2).filter (fun c => decide (c ∉ P.ids ++ [x]))
    else P.pend r s.1
  react := fun s r i =>
    if x ∈ P.pend r s.1 then
      P.reactNew x m i s.1 s.2 fun q' => P.join x m i.env (P.react s.1 r i) q'
    else P.join x m i.env (P.react s.1 r i) s.2

/-- The chain: first the pair `a`, `b`, then the automata of `rest` one by one. -/
def Sys.productF (S : SysA Ev Env Out) (depth : Nat) (a b : Nat) (rest : List Nat) : OpenF Ev Env Out :=
  rest.foldl (fun P x => P.mul x (S.aut x)) (OpenF.pair depth a b (S.aut a) (S.aut b))

/-- Run a program when nobody is outside of the product. -/
def ProgF.run {St : Type} (ext : Config) : ProgF Ev Out St → St × List Out
  | .ret s          => (s, [])
  | .out z k        => let r := k.run ext; (r.1, z :: r.2)
  | .ask k          => (k ext).run ext
  | .send _ _ _ D k => (k D).run ext

def OpenF.step (P : OpenF Ev Env Out) (entry : Ev → Option Nat) (ext : Config) (s : P.State)
    (i : Input Ev Env) : P.State × List Out :=
  match entry i.event with
  | none   => (s, [])
  | some r => (P.react s r i).run ext

def OpenF.run (P : OpenF Ev Env Out) (entry : Ev → Option Nat) (ext : Config) :
    List (Input Ev Env) → P.State → List (P.State × List Out)
  | [],     _ => []
  | i :: w, s => let r := P.step entry ext s i; r :: P.run entry ext w r.1

/-! ### Requirements -/

/-- On the event `e` automaton `a` can send `e'` to `x`. -/
def Sys.SendsOn (S : SysA Ev Env Out) (a : Nat) (e : Ev) (x : Nat) (e' : Ev) : Prop :=
  ∃ s, ∃ t ∈ (S.aut a).trans s e, Act.send x e' ∈ t.outputs

/-- The number of the multiplication step at which `a` enters the product: positions 1 and 2 of the
order are one step (`step` in Applicability.kt). -/
def stepOf (ord : List Nat) (a : Nat) : Nat := max (ord.idxOf a) 1

/-- Requirement 2: the sender enters the product not later than the receiver. (An automaton
does not send events to itself. For the automata after the pair "not later" means "earlier".) -/
def Req2P (S : SysA Ev Env Out) (ord : List Nat) : Prop :=
  ∀ a ∈ S.ids, ∀ x ∈ S.ids, S.Sends a x → a ≠ x ∧ stepOf ord a ≤ stepOf ord x

/-- Requirement 3, only for events that come from outside: if `x` and `y` are nested in one state and `x` is
listed earlier, `u` is `x` or nested in it, `d` is `y` or nested in it, both react on the same EXTERNAL
event, then `d` is multiplied before `u` (see `Req3On`). -/
def Req3Ext (S : SysA Ev Env Out) (entry : Ev → Option Nat) (ord : List Nat) : Prop :=
  ∀ e, entry e ≠ none → Req3On S ord (fun a => (S.aut a).ReactsOn e)

/-- `e` can come to `x` as a result of an event addressed inside the pair `x`, `y`: `y` sends it to
`x`, or `x` sends it to `y` and is itself nested in `y`. -/
def Arrives (S : SysA Ev Env Out) (x y : Nat) (e : Ev) : Prop :=
  (∃ e0, S.SendsOn y e0 x e) ∨ ((∃ s, x ∈ (S.aut y).nested s) ∧ ∃ e0, S.SendsOn x e0 y e)

/-- No callback in the pair: when `x` reacts on an event that came by an event addressed inside the pair, it
sends nothing to the other member. -/
def NoCallback (S : SysA Ev Env Out) (a b : Nat) : Prop :=
  (∀ e e', Arrives S a b e → ¬ S.SendsOn a e b e') ∧ (∀ e e', Arrives S b a e → ¬ S.SendsOn b e a e')

end Fsm
