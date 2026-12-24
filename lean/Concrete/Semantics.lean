/-!
# Reference semantics of a system of nested automata

This file is a hand translation of the class `StateAutomatons` in `src/Modulator.kt`
(our reference simulator).  The same functions run the original system (several automata)
and the product (a system that consists of one automaton) - exactly as the Kotlin
function `checkEquivalence` does.

Names are numbers.  An event id `s` has an even number `2*k`; the id `"!" ++ s` (negation of an
environment condition) has the number `2*k+1`.  So the Kotlin operation `removePrefix("!")`
is the division by 2.  The number 0 is reserved for the event `"*"` ("any other event").
-/

namespace Concrete

/-- How an automaton declares an event id (the three subclasses of `EventInput` in Kotlin). -/
inductive Kind where
  /-- `EnvironmentEventInput`: an external event, an output action or an environment condition -/
  | env
  /-- `AutomationEventInput`: an event exchanged with the automaton `a` -/
  | auto (a : Nat)
  /-- `AutomationStateEventInput`: the condition "`a` is in the state `s`" (`eq = true`)
      or "`a` is not in the state `s`" (`eq = false`) -/
  | state (a s : Nat) (eq : Bool)
deriving Repr

/-- A transition; its source is the state that contains it. -/
structure Trans where
  event : Nat
  guard : List Nat
  out   : List Nat
  to    : Nat
deriving Repr

/-- A state: entry actions, nested automata, outgoing transitions in list order. -/
structure State where
  id     : Nat
  enter  : List Nat
  nested : List Nat
  trans  : List Trans
deriving Repr

/-- `ids` has one element for an original automaton and all the original ids for a product. -/
structure Automaton where
  ids    : List Nat
  start  : Nat
  events : List (Nat × Kind)
  states : List State
deriving Repr

abbrev System := List Automaton

/-- Values of the environment conditions during one step. -/
abbrev Valuation := Nat → Bool

/-- One input: an event and the values of ALL environment conditions. -/
abbrev Letter := Nat × Valuation

/-- The event `"*"`. -/
def star : Nat := 0

/-! ## Lookups -/

def memb (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || memb x ys

/-- How the automaton declares the id (`Automaton.getEvents`). -/
def kindOf (e : Nat) : List (Nat × Kind) → Option Kind
  | [] => none
  | (x, k) :: r => match Nat.beq e x with
    | true => some k
    | false => kindOf e r

/-- `automatonById`: position of the automaton that has the id. -/
def indexOf (a : Nat) : System → Option Nat
  | [] => none
  | A :: r => match memb a A.ids with
    | true => some 0
    | false => match indexOf a r with
      | some i => some (i + 1)
      | none => none

def emptyAutomaton : Automaton := ⟨[], 0, [], []⟩

def automatonAt : System → Nat → Automaton
  | [], _ => emptyAutomaton
  | A :: _, 0 => A
  | _ :: r, i + 1 => automatonAt r i

def stateAt : List Nat → Nat → Nat
  | [], _ => 0
  | s :: _, 0 => s
  | _ :: r, i + 1 => stateAt r i

def setAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: r, 0, x => x :: r
  | s :: r, i + 1, x => s :: setAt r i x

/-- `Automaton.getState`.  (Kotlin fails if there is no such state; `wellFormed` below excludes this.) -/
def findState (id : Nat) : List State → State
  | [] => ⟨id, [], [], []⟩
  | s :: r => match Nat.beq id s.id with
    | true => s
    | false => findState id r

/-- The current state of the automaton number `i`; `st` is the vector of current states. -/
def current (S : System) (st : List Nat) (i : Nat) : State :=
  findState (stateAt st i) (automatonAt S i).states

/-! ## Choice of a transition -/

/-- One literal of a guard (`canExecuteTransition`). An undeclared id is ignored, as in Kotlin. -/
def holds (S : System) (v : Valuation) (A : Automaton) (st : List Nat) (g : Nat) : Bool :=
  match kindOf g A.events with
  | none => true
  | some .env => match Nat.beq (g % 2) 0 with
    | true => v (g / 2)
    | false => !(v (g / 2))
  | some (.auto a) => match indexOf a S with
    | none => true
    | some _ => false
  | some (.state a s eq) => match indexOf a S with
    | none => true
    | some j => match eq with
      | true => Nat.beq (stateAt st j) s
      | false => !(Nat.beq (stateAt st j) s)

def holdsAll (S : System) (v : Valuation) (A : Automaton) (st : List Nat) : List Nat → Bool
  | [] => true
  | g :: gs => holds S v A st g && holdsAll S v A st gs

def firstEnabled (S : System) (v : Valuation) (A : Automaton) (st : List Nat) :
    List Trans → Option Trans
  | [] => none
  | t :: ts => match holdsAll S v A st t.guard with
    | true => some t
    | false => firstEnabled S v A st ts

def onEvent (e : Nat) : List Trans → List Trans
  | [] => []
  | t :: ts => match Nat.beq t.event e with
    | true => t :: onEvent e ts
    | false => onEvent e ts

/-- Transitions on the event itself; if the state has none of them, the transitions on `"*"`. -/
def candidates (e : Nat) (ts : List Trans) : List Trans :=
  match onEvent e ts with
  | [] => onEvent star ts
  | c :: cs => c :: cs

/-! ## Reactions -/

/-- States of all automata, the outputs collected so far, and the automata (by number) that already
got the event that is being delivered. -/
structure Cfg where
  st   : List Nat
  out  : List Nat
  seen : List Nat
deriving Repr

/-- A loop over a list where a pass may fail (`none` = the fuel has run out). -/
def loop {α : Type} (f : Cfg → α → Option Cfg) : Cfg → List α → Option Cfg
  | c, [] => some c
  | c, x :: xs => match f c x with
    | none => none
    | some c' => loop f c' xs

/-- `mapNotNull { automatonById[it] }`: go to the automaton with the id `a`; skip an unknown id. -/
def forId {α : Type} (S : System) (a : Nat) (skip : α) (go : Nat → α) : α :=
  match indexOf a S with
  | none => skip
  | some j => go j

/-- `executeAutomaton`: the automaton `i` itself reacts to the event.  `deliver` hands an addressed
event over to its receiver, in place. -/
def fire (S : System) (v : Valuation) (deliver : Nat → Nat → Cfg → Option Cfg)
    (i e : Nat) (c : Cfg) : Option Cfg :=
  let A := automatonAt S i
  match firstEnabled S v A c.st (candidates e (current S c.st i).trans) with
  | none => some c
  | some t =>
    let emit (c : Cfg) (o : Nat) : Option Cfg :=
      match kindOf o A.events with
      | none => some c
      | some (.auto a) => match indexOf a S with
        | none => some { c with out := c.out ++ [o] }
        | some j => match deliver j o { c with seen := [] } with
          | none => none
          | some c' => some { c' with seen := c.seen }
      | some _ => some { c with out := c.out ++ [o] }
    loop emit { c with st := setAt c.st i t.to } (t.out ++ (findState t.to A.states).enter)

/-- `deliverAddressed`: the event goes to the receiver, then to the automata nested in the state where the
receiver was before its transition.  `none` = the fuel has run out. -/
def deliver (S : System) (v : Valuation) : Nat → Nat → Nat → Cfg → Option Cfg
  | 0, _, _, _ => none
  | n + 1, i, e, c =>
    match memb i c.seen with
    | true => some c
    | false =>
      let before := current S c.st i
      match fire S v (deliver S v n) i e { c with seen := i :: c.seen } with
      | none => none
      | some c' => loop (fun c a => forId S a (some c) fun j => deliver S v n j e c) c' before.nested

/-- `executeWithNested`: the automata nested in the current state react first, in list order, then the
automaton itself.  An automaton nested in several places gets the event once. -/
def react (S : System) (v : Valuation) : Nat → Nat → Nat → Cfg → Option Cfg
  | 0, _, _, _ => none
  | n + 1, i, e, c =>
    match memb i c.seen with
    | true => some c
    | false =>
      match loop (fun c a => forId S a (some c) fun j => react S v n j e c)
          { c with seen := i :: c.seen } (current S c.st i).nested with
      | none => none
      | some c' => fire S v (deliver S v n) i e c'

/-- The external event goes to the first automaton that declares it as an environment event. -/
def root (e : Nat) : System → Option Nat
  | [] => none
  | A :: r => match kindOf e A.events with
    | some .env => some 0
    | _ => match root e r with
      | some i => some (i + 1)
      | none => none

/-- `StateAutomatons.execute`: one external event.  The result: new states and the outputs. -/
def step (S : System) (fuel : Nat) (st : List Nat) (l : Letter) : Option (List Nat × List Nat) :=
  match root l.1 S with
  | none => some (st, [])
  | some i => match react S l.2 fuel i l.1 ⟨st, [], []⟩ with
    | none => none
    | some c => some (c.st, c.out)

/-- Outputs of the system for a word, letter by letter.  `none` = the fuel has run out. -/
def run (S : System) (fuel : Nat) : List Nat → List Letter → Option (List (List Nat))
  | _, [] => some []
  | st, l :: w => match step S fuel st l with
    | none => none
    | some (st', out) => match run S fuel st' w with
      | none => none
      | some outs => some (out :: outs)

def startStates (S : System) : List Nat := S.map (·.start)

/-- Behaviour of the system: the outputs for every step of the word, from the start states. -/
def outputs (S : System) (fuel : Nat) (w : List Letter) : Option (List (List Nat)) :=
  run S fuel (startStates S) w

/-! ## Data without ambiguity

Kotlin keeps automata, events and states in maps and fails on a missing state.  If ids do not repeat and all
states exist, a map and the "first in the list" lookups used here are the same thing. -/

def distinct : List Nat → Bool
  | [] => true
  | x :: xs => !(memb x xs) && distinct xs

def wellFormed (S : System) : Bool :=
  distinct (S.flatMap (·.ids)) &&
  S.all fun A =>
    let ids := A.states.map (·.id)
    distinct ids && distinct (A.events.map (·.1)) && memb A.start ids &&
    A.states.all fun s => s.trans.all fun t => memb t.to ids

/-- The system is one ordinary automaton: no nested automata, no addressed events, no conditions on states of
other automata.  Then `step` is just "the first transition whose guard holds". -/
def isSingle : System → Bool
  | [A] => A.events.all (fun (_, k) => match k with | .env => true | _ => false) &&
      A.states.all fun s => s.nested.isEmpty
  | _ => false

end Concrete
