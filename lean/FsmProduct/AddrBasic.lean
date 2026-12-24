/-
Definitions of stage 2: addressed events.

What is new compared with `Basic.lean`:
* an output of a transition is an action: either a real output `out z`, or an event `send x e`
  addressed to automaton `x`;
* on `send x e` automaton `x` reacts at once, in place; after it the automata nested in the state
  of `x` BEFORE its transition get the same event, in list order, and so on to any depth
  (`deliverAddressed` of Kotlin). One delivery visits every automaton at most once.

The system (`Sys.stepA`) is the reference meaning. The product is again built by multiplying one
automaton at a time. A joint reaction is now a small PROGRAM (`Prog`): give an output, ask for
the states of the automata outside of the product, send an event to an automaton
outside of the product. When automaton `x` is multiplied in, the sends to `x` are replaced
by the reaction of `x`, and the questions about the state of `x` are answered.

Not covered / different from the Kotlin program:
* Kotlin keeps a joint reaction as flat transitions (guard, list of outputs): all guards of a joint
  transition are checked at one moment. A program can also check a guard after a send. So the
  product here is always at least as exact as the Kotlin one;
* an event addressed to an unknown automaton is ignored (Kotlin sometimes puts it to the outputs);
* everything listed in `Basic.lean`, except addressed events.
-/
import FsmProduct.Main

namespace Fsm

/-- One action of a transition. -/
inductive Act (Ev Out : Type) where
  | out  (z : Out)
  | send (x : Nat) (e : Ev)

/-- Automata and systems with addressed events. -/
abbrev AutA (Ev Env Out : Type) := Automaton Ev Env (Act Ev Out)
abbrev SysA (Ev Env Out : Type) := Sys Ev Env (Act Ev Out)

/-- States of all automata and the outputs so far. -/
abbrev World (Out : Type) := Config × List Out

variable {Ev Env Out : Type}

/-! ### The system (reference meaning) -/

/-- One action; `del x e w` is the delivery of the addressed event. -/
def act (del : Nat → Ev → World Out → World Out) (w : World Out) : Act Ev Out → World Out
  | .out z    => (w.1, w.2 ++ [z])
  | .send x e => del x e w

/-- `executeAutomaton` of Kotlin: automaton `a` reacts on `e`: first the state is changed, then
the actions are done one by one. -/
def Sys.exec (S : SysA Ev Env Out) (env : Env) (del : Nat → Ev → World Out → World Out)
    (a : Nat) (e : Ev) (w : World Out) : World Out :=
  match (S.aut a).find ⟨e, env⟩ (w.1 a) w.1 with
  | none   => w
  | some t => t.outputs.foldl (act del) (upd w.1 a t.target, w.2)

/-- The automata of the system nested in state `s` of `a`. -/
def Sys.nestIn (S : SysA Ev Env Out) (a s : Nat) : List Nat :=
  ((S.aut a).nested s).filter (fun b => decide (b ∈ S.ids))

/-- `deliverAddressed` of Kotlin. The second part of the pair is the set of automata that
already got this event. The first argument bounds the depth. -/
def Sys.deliver (S : SysA Ev Env Out) (env : Env) :
    Nat → Ev → World Out × List Nat → Nat → World Out × List Nat
  | 0,     _, p, _ => p
  | f + 1, e, p, x =>
    if x ∈ p.2 then p
    else
      let send := fun y e' w => if y ∈ S.ids then (S.deliver env f e' (w, []) y).1 else w
      (S.nestIn x (p.1.1 x)).foldl (S.deliver env f e) (S.exec env send x e p.1, x :: p.2)

/-- An addressed event: a new delivery with nobody visited. -/
def Sys.sendA (S : SysA Ev Env Out) (env : Env) (depth : Nat) (y : Nat) (e : Ev) (w : World Out) :
    World Out :=
  if y ∈ S.ids then (S.deliver env depth e (w, []) y).1 else w

/-- `executeWithNested` of Kotlin: nested automata first, then the automaton itself. -/
def Sys.visitA (S : SysA Ev Env Out) (i : Input Ev Env) (depth : Nat) :
    Nat → World Out × List Nat → Nat → World Out × List Nat
  | 0,     p, _ => p
  | f + 1, p, a =>
    if a ∈ p.2 then p
    else
      let r := (S.nest p.1.1 a).foldl (S.visitA i depth f) (p.1, a :: p.2)
      (S.exec i.env (S.sendA i.env depth) a i.event r.1, r.2)

/-- One step of the system. -/
def Sys.stepA (S : SysA Ev Env Out) (depth : Nat) (i : Input Ev Env) (σ : Config) : World Out :=
  (S.visitA i depth depth ((σ, []), []) S.root).1

def Sys.runA (S : SysA Ev Env Out) (depth : Nat) : List (Input Ev Env) → Config → List (World Out)
  | [],     _ => []
  | i :: w, σ => let r := S.stepA depth i σ; r :: S.runA depth w r.1

/-! ### Programs of joint reactions and the pairwise product -/

/-- A joint reaction of a product with states `St`:
* `ret s`        : the end, the new state is `s`;
* `out z k`      : output `z`, then `k`;
* `ask k`        : look at the states of the automata outside of the product;
* `send s y e k` : send `e` to `y` outside of the product; at this moment the product is in `s`. -/
inductive Prog (Ev Out St : Type) where
  | ret  (s : St)
  | out  (z : Out) (k : Prog Ev Out St)
  | ask  (k : Config → Prog Ev Out St)
  | send (s : St) (y : Nat) (e : Ev) (k : Prog Ev Out St)

/-- The actions `l` as a program, when the product is in the state `s`. -/
def Prog.acts {St : Type} (s : St) : List (Act Ev Out) → Prog Ev Out St → Prog Ev Out St
  | [],             k => k
  | .out z :: l,    k => .out z (acts s l k)
  | .send y e :: l, k => .send s y e (acts s l k)

/-- An open automaton with addressed events. `frame` gives the states, the start, the view and the
nested automata exactly as in stage 1 (its `step` is not used here); `react` is the joint reaction. -/
structure OpenA (Ev Env Out : Type) where
  frame : Open Ev Env (Act Ev Out)
  react : frame.State → Input Ev Env → Prog Ev Out frame.State

/-- One automaton: P(1). -/
def OpenA.single (a : Nat) (m : AutA Ev Env Out) : OpenA Ev Env Out where
  frame := Open.single a m
  react := fun (s : Nat) i => .ask fun ext =>
    match m.find i s (upd ext a s) with
    | none   => .ret s
    | some t => .acts t.target t.outputs (.ret t.target)

/-- The reaction of the new automaton `x`, which is in state `q`, while the old product `P` is in
state `p`. Then the work goes on as `k (new state of x)`. -/
def OpenA.reactNew (P : OpenA Ev Env Out) (x : Nat) (m : AutA Ev Env Out) (i : Input Ev Env)
    (p : P.frame.State) (q : Nat) (k : Nat → Prog Ev Out (P.frame.State × Nat)) :
    Prog Ev Out (P.frame.State × Nat) :=
  .ask fun ext =>
    match m.find i q (P.frame.view p (upd ext x q)) with
    | none   => k q
    | some t => .acts (p, t.target) t.outputs (k t.target)

/-- Multiply `x` into a joint reaction of `P`; `q` is the current state of `x`.
* a question is answered: `x` is in `q`;
* a send to `x` is replaced by the reaction of `x`, and the automata nested in the old state of `x`
  get the same event;
* a send to another automaton stays. -/
def OpenA.join (P : OpenA Ev Env Out) (x : Nat) (m : AutA Ev Env Out) (env : Env) :
    Prog Ev Out P.frame.State → Nat → Prog Ev Out (P.frame.State × Nat)
  | .ret s,        q => .ret (s, q)
  | .out z k,      q => .out z (P.join x m env k q)
  | .ask k,        q => .ask fun ext => P.join x m env (k (upd ext x q)) q
  | .send s y e k, q =>
    if y = x then
      P.reactNew x m ⟨e, env⟩ s q fun q' =>
        .acts (s, q') ((m.nested q).map (fun c => .send c e)) (P.join x m env k q')
    else .send (s, q) y e (P.join x m env k q)

/-- Pairwise product with addressed events. On an external event the new automaton reacts first
(only if it is nested in the current state of `P`), then `P` reacts. -/
def OpenA.mul (P : OpenA Ev Env Out) (x : Nat) (m : AutA Ev Env Out) : OpenA Ev Env Out where
  frame := P.frame.mul x m
  react := fun (s : P.frame.State × Nat) i =>
    if x ∈ P.frame.nested s.1 then
      P.reactNew x m i s.1 s.2 fun q' => P.join x m i.env (P.react s.1 i) q'
    else P.join x m i.env (P.react s.1 i) s.2

/-- The chain of products. -/
def Sys.productA (S : SysA Ev Env Out) (a : Nat) (rest : List Nat) : OpenA Ev Env Out :=
  rest.foldl (fun P x => P.mul x (S.aut x)) (OpenA.single a (S.aut a))

/-- Run a program when there is nobody outside of the product any more: the questions get
the fixed answer `ext`, sends have no receiver. -/
def Prog.run {St : Type} (ext : Config) : Prog Ev Out St → St × List Out
  | .ret s        => (s, [])
  | .out z k      => let r := k.run ext; (r.1, z :: r.2)
  | .ask k        => (k ext).run ext
  | .send _ _ _ k => k.run ext

/-- One step and the work on a word of the finished product. -/
def OpenA.step (P : OpenA Ev Env Out) (ext : Config) (s : P.frame.State) (i : Input Ev Env) :
    P.frame.State × List Out := (P.react s i).run ext

def OpenA.run (P : OpenA Ev Env Out) (ext : Config) :
    List (Input Ev Env) → P.frame.State → List (P.frame.State × List Out)
  | [],     _ => []
  | i :: w, s => let r := P.step ext s i; r :: P.run ext w r.1

/-! ### Requirements for addressed events -/

/-- Automaton `a` has a transition that sends an event to `x`. -/
def Sys.Sends (S : SysA Ev Env Out) (a x : Nat) : Prop :=
  ∃ s e, ∃ t ∈ (S.aut a).trans s e, ∃ e', Act.send x e' ∈ t.outputs

/-- Requirement 2: the sender of an addressed event is multiplied before the receiver.
So nobody sends an event back (no callbacks), also in the first pair. -/
def Req2 (S : SysA Ev Env Out) (ord : List Nat) : Prop :=
  ∀ a ∈ S.ids, ∀ x ∈ S.ids, S.Sends a x → Before ord a x

/-- Below every receiver of addressed events the nesting is a tree: an automaton has one
parent there and is written once in a list of nested automata. (Elsewhere an automaton may
be nested in many places.) -/
def ReceiverTree (S : SysA Ev Env Out) : Prop :=
  ∀ a ∈ S.ids, ∀ r ∈ S.ids, S.Sends a r →
    (∀ p, Below S r p → ∀ s, ((S.aut p).nested s).Nodup) ∧
    (∀ p q, Below S r p → Below S r q → ∀ s s' c, c ∈ S.ids →
      c ∈ (S.aut p).nested s → c ∈ (S.aut q).nested s' → p = q)

end Fsm
