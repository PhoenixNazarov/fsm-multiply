/-
Definitions of stage 1.

What is defined here:
* automata with nested automata, guards, outputs and transition priorities;
* the step of a SYSTEM of such automata (the reference meaning, `Sys.step`):
  nested automata react first, in list order, then the automaton itself;
* an OPEN automaton: an automaton whose guards may still ask for the states of
  automata that are not in the product yet;
* the pairwise product `Open.mul` of an open automaton and ONE more automaton,
  and the chain  P1 = m1,  P(k+1) = P(k) * m(k+1).

The product never calls the step of the system. It only uses P(k) and m(k+1).

Not covered here, compared with the Kotlin program:
* addressed events (see `AddrBasic.lean`);
* the texts of guards: a guard is a function of the environment and of the
  states of the automata, so splitting and simplification of guards is not modelled;
* output actions of a state on entry: put them at the end of `outputs` of every
  transition that leads to this state (Kotlin does exactly this in one step);
* transitions on any event ("*"): `trans` is a function of the event, so it can
  already return the "*" transitions for the events that have no own ones.
-/

namespace Fsm

/-- The states of all automata: number of an automaton ↦ number of its state. -/
abbrev Config := Nat → Nat

/-- Change the state of one automaton. -/
def upd (σ : Config) (a s : Nat) : Config := fun b => if b = a then s else σ b

/-- One transition. The guard sees the environment conditions and the current
states of all automata. -/
structure Trans (Env Out : Type) where
  guard   : Env → Config → Bool
  target  : Nat
  outputs : List Out

/-- One automaton. `states` has one entry per state: the ordered list of the automata
nested in this state. `trans s e` are the transitions from `s` on `e`, most
important first. -/
structure Automaton (Ev Env Out : Type) where
  start  : Nat
  states : List (List Nat)
  trans  : Nat → Ev → List (Trans Env Out)

/-- One input: an event together with the values of the environment conditions. -/
structure Input (Ev Env : Type) where
  event : Ev
  env   : Env

variable {Ev Env Out : Type}

/-- The automata nested in state `s`. -/
def Automaton.nested (m : Automaton Ev Env Out) (s : Nat) : List Nat := m.states.getD s []

/-- The first transition from state `s` whose guard holds in `σ`. -/
def Automaton.find (m : Automaton Ev Env Out) (i : Input Ev Env) (s : Nat) (σ : Config) :
    Option (Trans Env Out) :=
  (m.trans s i.event).find? (fun t => t.guard i.env σ)

/-- The reaction of one automaton in state `s`: its new state and its outputs.
If no transition fires, the state stays and there are no outputs. -/
def Automaton.react (m : Automaton Ev Env Out) (i : Input Ev Env) (s : Nat) (σ : Config) :
    Nat × List Out :=
  match m.find i s σ with
  | none   => (s, [])
  | some t => (t.target, t.outputs)

/-! ### The system (reference meaning) -/

/-- A system: the numbers of its automata, the automata, and the root, which gets
the external events. -/
structure Sys (Ev Env Out : Type) where
  ids  : List Nat
  aut  : Nat → Automaton Ev Env Out
  root : Nat

/-- The automata nested in the current state of `a`. Unknown numbers are ignored. -/
def Sys.nest (S : Sys Ev Env Out) (σ : Config) (a : Nat) : List Nat :=
  ((S.aut a).nested (σ a)).filter (fun b => decide (b ∈ S.ids))

/-- What changes during one step of the system: states, outputs so far, and the
automata that already got the event. -/
structure St (Out : Type) where
  σ    : Config
  out  : List Out
  done : List Nat

/-- Automaton `a` itself reacts. -/
def Sys.fire (S : Sys Ev Env Out) (i : Input Ev Env) (st : St Out) (a : Nat) : St Out :=
  let r := (S.aut a).react i (st.σ a) st.σ
  { st with σ := upd st.σ a r.1, out := st.out ++ r.2 }

/-- `executeWithNested` of Kotlin. The first argument bounds the depth of nesting. -/
def Sys.visit (S : Sys Ev Env Out) (i : Input Ev Env) : Nat → St Out → Nat → St Out
  | 0,     st, _ => st
  | f + 1, st, a =>
    if a ∈ st.done then st
    else
      let st1 := { st with done := a :: st.done }
      let st2 := (S.nest st1.σ a).foldl (S.visit i f) st1
      S.fire i st2 a

/-- One step of the system: the root is visited. -/
def Sys.step (S : Sys Ev Env Out) (depth : Nat) (i : Input Ev Env) (σ : Config) :
    Config × List Out :=
  let st := S.visit i depth ⟨σ, [], []⟩ S.root
  (st.σ, st.out)

/-- The work of the system on a finite word: the states and the outputs after every step. -/
def Sys.run (S : Sys Ev Env Out) (depth : Nat) : List (Input Ev Env) → Config → List (Config × List Out)
  | [],     _ => []
  | i :: w, σ => let r := S.step depth i σ; r :: S.run depth w r.1

/-! ### Open automata and the pairwise product -/

/-- An open automaton `P(k)`.
* `view s ext` : states of all automata, when the product is in `s` and the automata
  outside of the product have the states `ext`;
* `ids`    : numbers of the automata inside the product;
* `nested` : active nested automata that are not in the product yet;
* `step`   : reaction; `ext` answers the guards on automata outside of the product;
* `all`    : list of all combinations of states (used only for counting). -/
structure Open (Ev Env Out : Type) where
  State  : Type
  start  : State
  ids    : List Nat
  view   : State → Config → Config
  nested : State → List Nat
  step   : Config → State → Input Ev Env → State × List Out
  all    : List State

/-- One automaton as an open automaton: P(1). -/
def Open.single (a : Nat) (m : Automaton Ev Env Out) : Open Ev Env Out where
  State  := Nat
  start  := m.start
  ids    := [a]
  view   := fun s ext => upd ext a s
  nested := fun s => (m.nested s).filter (fun b => decide (b ≠ a))
  step   := fun ext s i => m.react i s (upd ext a s)
  all    := List.range m.states.length

/-- Pairwise product `P * m`, where `m` has number `x`.
In a joint step `m` reacts first, and only if it is nested in the current state of `P`.
Then `P` reacts and its guards on `x` see the new state of `m`. -/
def Open.mul (P : Open Ev Env Out) (x : Nat) (m : Automaton Ev Env Out) : Open Ev Env Out where
  State  := P.State × Nat
  start  := (P.start, m.start)
  ids    := P.ids ++ [x]
  view   := fun s ext => P.view s.1 (upd ext x s.2)
  nested := fun s =>
    if x ∈ P.nested s.1 then
      (P.nested s.1 ++ m.nested s.2).filter (fun b => decide (b ∉ P.ids ++ [x]))
    else P.nested s.1
  step   := fun ext s i =>
    let r1 := if x ∈ P.nested s.1 then m.react i s.2 (P.view s.1 (upd ext x s.2)) else (s.2, [])
    let r2 := P.step (upd ext x r1.1) s.1 i
    ((r2.1, r1.1), r1.2 ++ r2.2)
  all    := P.all.flatMap (fun p => (List.range m.states.length).map (fun q => (p, q)))

/-- The chain of products: `P1 = m(a)`, then the automata of `rest` one by one. -/
def Sys.product (S : Sys Ev Env Out) (a : Nat) (rest : List Nat) : Open Ev Env Out :=
  rest.foldl (fun P x => P.mul x (S.aut x)) (Open.single a (S.aut a))

/-- The work of an open automaton on a finite word. The automata outside keep the states `ext`. -/
def Open.run (P : Open Ev Env Out) (ext : Config) :
    List (Input Ev Env) → P.State → List (P.State × List Out)
  | [],     _ => []
  | i :: w, s => let r := P.step ext s i; r :: P.run ext w r.1

end Fsm
