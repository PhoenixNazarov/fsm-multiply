/-
Link between the two formal models of the Kotlin simulator.

`Concrete/Semantics.lean` is a separate, line by line translation of the class `StateAutomatons`
(strings of actions, declared events, lists of states). Here it is proved that for ANY system of that form the
model `Sys.runF` of the general theorem gives the same outputs (`outputs_link`). So the general
theorem speaks about the same simulator (`product_outputs`), and for the slot machine the product
gives the outputs of the simulator on all words (`jackpot_outputs`).

`Concrete.outputs S fuel w = none` means that the recursion was cut by `fuel`; the statements are for `some`.
-/
import FsmProduct.FullGame

namespace Fsm.FullGame

open Concrete (System Valuation Cfg)

/-! ### Lists of states -/

theorem stateAt_eq : ∀ (st : List Nat) (n : Nat), st.length = n →
    (List.range n).map (Concrete.stateAt st) = st
  | [], n, h => by subst h; rfl
  | s :: st, n, h => by
    subst h
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    exact congrArg (s :: ·) (stateAt_eq st _ rfl)

theorem setAt_length (x : Nat) : ∀ (st : List Nat) (i : Nat), (Concrete.setAt st i x).length = st.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: st, i + 1 => congrArg (· + 1) (setAt_length x st i)

theorem stateAt_setAt (x : Nat) : ∀ (st : List Nat) (i : Nat), i < st.length →
    Concrete.stateAt (Concrete.setAt st i x) = upd (Concrete.stateAt st) i x
  | [], i, h => by simp at h
  | s :: st, 0, _ => by
    funext j
    cases j with
    | zero => simp [Concrete.setAt, Concrete.stateAt, upd]
    | succ j => simp [Concrete.setAt, Concrete.stateAt, upd]
  | s :: st, i + 1, h => by
    funext j
    cases j with
    | zero => simp [Concrete.setAt, Concrete.stateAt, upd]
    | succ j =>
      have := congrFun (stateAt_setAt x st i (by simpa using h)) j
      simp only [Concrete.setAt, Concrete.stateAt, upd] at this ⊢
      rw [this]; simp

theorem memb_iff (x : Nat) : ∀ l : List Nat, Concrete.memb x l = true ↔ x ∈ l
  | [] => by simp [Concrete.memb]
  | y :: l => by
    simp only [Concrete.memb, Bool.or_eq_true, memb_iff x l, List.mem_cons]
    exact or_congr ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl x⟩ Iff.rfl

theorem indexOf_lt (a : Nat) : ∀ (S : System) (j : Nat), Concrete.indexOf a S = some j → j < S.length
  | [], j, h => by simp [Concrete.indexOf] at h
  | A :: S, j, h => by
    simp only [Concrete.indexOf] at h
    split at h
    · rw [← Option.some.inj h]; simp
    · split at h
      · next i hi =>
        rw [← Option.some.inj h]
        have := indexOf_lt a S i hi
        simp; omega
      · simp at h

/-- The abstract picture of a configuration of the simulator. -/
def absW (c : Cfg) : World Nat := (Concrete.stateAt c.st, c.out)

section
variable (S : System)

theorem aut_nested (i s : Nat) : ((ofConcrete S).aut i).nested s =
    (Concrete.findState s (Concrete.automatonAt S i).states).nested.filterMap
      (fun a => Concrete.indexOf a S) := by
  show (List.map _ (List.range _)).getD s [] = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : s < (Concrete.automatonAt S i).states.foldl (fun n s => max n (s.id + 1)) 0
  · rw [List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h)]
    -- there is no state with such a number
    have : ∀ (l : List Concrete.State), (∀ q ∈ l, q.id ≠ s) → (Concrete.findState s l).nested = [] := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons q l ih =>
        intro hq
        simp only [Concrete.findState]
        split
        · next hs => exact absurd (Nat.eq_of_beq_eq_true hs).symm (hq q (List.mem_cons_self ..))
        · exact ih (fun q' h' => hq q' (List.mem_cons_of_mem _ h'))
    rw [this _ (fun q hq he => h (he ▸ lt_foldl_max _ 0 (Or.inl hq)))]
    rfl

theorem nestIn_eq (i s : Nat) : (ofConcrete S).nestIn i s =
    (Concrete.findState s (Concrete.automatonAt S i).states).nested.filterMap
      (fun a => Concrete.indexOf a S) := by
  unfold Sys.nestIn
  rw [aut_nested, List.filter_eq_self.2]
  intro j hj
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.1 hj
  simpa [ofConcrete] using indexOf_lt a S j ha

theorem find_eq (v : Valuation) (A : Concrete.Automaton) (e s : Nat) (st : List Nat)
    (hl : st.length = S.length) :
    (toAut S A).find ⟨e, v⟩ s (Concrete.stateAt st) =
      (Concrete.firstEnabled S v A st
        (Concrete.candidates e (Concrete.findState s A.states).trans)).map (toTrans S A) := by
  show (List.map (toTrans S A) (Concrete.candidates e _)).find? _ = _
  generalize Concrete.candidates e (Concrete.findState s A.states).trans = ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have hg : (toTrans S A t).guard v (Concrete.stateAt st) = Concrete.holdsAll S v A st t.guard := by
      show Concrete.holdsAll S v A ((List.range S.length).map (Concrete.stateAt st)) t.guard = _
      rw [stateAt_eq st _ hl]
    simp only [List.map_cons, List.find?_cons, Concrete.firstEnabled, hg]
    cases Concrete.holdsAll S v A st t.guard with
    | true => rfl
    | false => exact ih

/-- One action, as inside `Concrete.fire`. -/
def emitC (A : Concrete.Automaton) (d : Nat → Nat → Cfg → Option Cfg) (c : Cfg) (o : Nat) : Option Cfg :=
  match Concrete.kindOf o A.events with
  | none => some c
  | some (.auto a) => match Concrete.indexOf a S with
    | none => some { c with out := c.out ++ [o] }
    | some j => match d j o { c with seen := [] } with
      | none => none
      | some c' => some { c' with seen := c.seen }
  | some _ => some { c with out := c.out ++ [o] }

/-- The delivery `d` of the simulator is the delivery `g` of the model. -/
def SameSend (d : Nat → Nat → Cfg → Option Cfg) (g : Nat → Nat → World Nat → World Nat) : Prop :=
  ∀ j e (c c' : Cfg), j < S.length → c.st.length = S.length → d j e { c with seen := [] } = some c' →
    c'.st.length = S.length ∧ absW c' = g j e (absW c)

theorem emits_link (A : Concrete.Automaton) {d g} (h : SameSend S d g) : ∀ (os : List Nat) (c c' : Cfg),
    c.st.length = S.length → Concrete.loop (emitC S A d) c os = some c' →
      c'.st.length = S.length ∧ c'.seen = c.seen ∧
      absW c' = (os.filterMap (toAct S A)).foldl (act g) (absW c) := by
  intro os
  induction os with
  | nil => intro c c' hl he; rw [← Option.some.inj he]; exact ⟨hl, rfl, rfl⟩
  | cons o os ih =>
    intro c c' hl he
    simp only [Concrete.loop] at he
    split at he
    · simp at he
    · next c1 h1 =>
      have step : c1.st.length = S.length ∧ c1.seen = c.seen ∧
          (o :: os).filterMap (toAct S A) = (toAct S A o).toList ++ os.filterMap (toAct S A) ∧
          absW c1 = (toAct S A o).toList.foldl (act g) (absW c) := by
        have hfm : (o :: os).filterMap (toAct S A) =
            (toAct S A o).toList ++ os.filterMap (toAct S A) := by
          rw [List.filterMap_cons]; cases toAct S A o <;> rfl
        suffices h : c1.st.length = S.length ∧ c1.seen = c.seen ∧
            absW c1 = (toAct S A o).toList.foldl (act g) (absW c) from ⟨h.1, h.2.1, hfm, h.2.2⟩
        unfold emitC at h1
        unfold toAct
        cases hk : Concrete.kindOf o A.events with
        | none => rw [hk] at h1; rw [← Option.some.inj h1]; exact ⟨hl, rfl, rfl⟩
        | some k =>
          rw [hk] at h1
          cases k with
          | env => rw [← Option.some.inj h1]; exact ⟨hl, rfl, rfl⟩
          | state => rw [← Option.some.inj h1]; exact ⟨hl, rfl, rfl⟩
          | auto a =>
            simp only at h1 ⊢
            cases hi : Concrete.indexOf a S with
            | none => rw [hi] at h1; rw [← Option.some.inj h1]; exact ⟨hl, rfl, rfl⟩
            | some j =>
              rw [hi] at h1
              simp only at h1 ⊢
              split at h1
              · simp at h1
              · next c2 h2 =>
                have := h j o c c2 (indexOf_lt a S j hi) hl h2
                rw [← Option.some.inj h1]
                exact ⟨this.1, rfl, this.2⟩
      obtain ⟨e1, e2, e3⟩ := ih c1 c' step.1 he
      refine ⟨e1, e2.trans step.2.1, ?_⟩
      rw [e3, step.2.2.1, List.foldl_append, step.2.2.2]

theorem fire_link (v : Valuation) {d g} (h : SameSend S d g) (i e : Nat) (c c' : Cfg) (hi : i < S.length)
    (hl : c.st.length = S.length) (he : Concrete.fire S v d i e c = some c') :
    c'.st.length = S.length ∧ c'.seen = c.seen ∧
      absW c' = (ofConcrete S).exec v g i e (absW c) := by
  have hfind := find_eq S v (Concrete.automatonAt S i) e (Concrete.stateAt c.st i) c.st hl
  change (match Concrete.firstEnabled S v (Concrete.automatonAt S i) c.st
      (Concrete.candidates e (Concrete.current S c.st i).trans) with
    | none => some c
    | some t => Concrete.loop (emitC S (Concrete.automatonAt S i) d) { c with st := Concrete.setAt c.st i t.to }
        (t.out ++ (Concrete.findState t.to (Concrete.automatonAt S i).states).enter)) = some c' at he
  change _ = (Concrete.firstEnabled S v (Concrete.automatonAt S i) c.st
      (Concrete.candidates e (Concrete.current S c.st i).trans)).map _ at hfind
  cases hf : Concrete.firstEnabled S v (Concrete.automatonAt S i) c.st
      (Concrete.candidates e (Concrete.current S c.st i).trans) with
  | none =>
    rw [hf] at he hfind
    rw [exec_none (S := ofConcrete S) (a := i) (e := e) (env := v) (w := absW c) hfind, ← Option.some.inj he]
    exact ⟨hl, rfl, rfl⟩
  | some t =>
    rw [hf] at he hfind
    rw [exec_some (S := ofConcrete S) (a := i) (e := e) (env := v) (w := absW c) hfind]
    have := emits_link S (Concrete.automatonAt S i) h _ _ c' (by simpa [setAt_length] using hl) he
    refine ⟨this.1, this.2.1, ?_⟩
    rw [this.2.2]
    show List.foldl _ (Concrete.stateAt (Concrete.setAt c.st i t.to), c.out) _ = _
    rw [stateAt_setAt _ _ _ (by omega)]
    rfl

/-- A loop over nested automata. -/
theorem nested_link {F : Nat → Cfg → Option Cfg}
    {G : World Nat × List Nat → Nat → World Nat × List Nat}
    (h : ∀ j (c c' : Cfg), j < S.length → c.st.length = S.length → F j c = some c' →
      c'.st.length = S.length ∧ (absW c', c'.seen) = G (absW c, c.seen) j) : ∀ (l : List Nat) (c c' : Cfg),
    c.st.length = S.length →
    Concrete.loop (fun c a => Concrete.forId S a (some c) fun j => F j c) c l = some c' →
      c'.st.length = S.length ∧
      (absW c', c'.seen) = (l.filterMap (fun a => Concrete.indexOf a S)).foldl G (absW c, c.seen) := by
  intro l
  induction l with
  | nil => intro c c' hl he; rw [← Option.some.inj he]; exact ⟨hl, rfl⟩
  | cons a l ih =>
    intro c c' hl he
    simp only [Concrete.loop] at he
    split at he
    · simp at he
    · next c1 h1 =>
      unfold Concrete.forId at h1
      cases hi : Concrete.indexOf a S with
      | none =>
        rw [hi] at h1
        rw [List.filterMap_cons_none (by exact hi)]
        rw [← Option.some.inj h1] at he
        exact ih c c' hl he
      | some j =>
        rw [hi] at h1
        rw [List.filterMap_cons_some (by exact hi), List.foldl_cons]
        have h2 := h j c c1 (indexOf_lt a S j hi) hl h1
        rw [← h2.2]
        exact ih c1 c' h2.1 he

theorem deliver_link (v : Valuation) (n : Nat) : ∀ (m : Nat), n ≤ m → ∀ (j e : Nat) (c c' : Cfg),
    j < S.length → c.st.length = S.length → Concrete.deliver S v n j e c = some c' →
      c'.st.length = S.length ∧
      (absW c', c'.seen) = (ofConcrete S).deliver v m e (absW c, c.seen) j := by
  induction n with
  | zero => intro m _ j e c c' _ _ h; simp [Concrete.deliver] at h
  | succ n ih =>
    intro m hm j e c c' hj hl he
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [deliver_succ]
    simp only [Concrete.deliver] at he
    split at he
    · next hs =>
      rw [if_pos ((memb_iff _ _).1 hs), ← Option.some.inj he]; exact ⟨hl, rfl⟩
    · next hs =>
      have hs' : ¬ j ∈ c.seen := fun h => by rw [(memb_iff _ _).2 h] at hs; simp at hs
      rw [if_neg hs']
      split at he
      · simp at he
      · next c1 h1 =>
        have hsend : SameSend S (Concrete.deliver S v n) ((ofConcrete S).sendA v m) := by
          intro j e c c' hj hl h
          have := ih m (by omega) j e { c with seen := [] } c' hj hl h
          refine ⟨this.1, ?_⟩
          unfold Sys.sendA
          rw [if_pos (by simpa [ofConcrete] using hj)]
          exact congrArg Prod.fst this.2
        obtain ⟨e1, e2, e3⟩ := fire_link S v hsend j e { c with seen := j :: c.seen } c1 hj hl h1
        have := nested_link S (F := fun j c => Concrete.deliver S v n j e c)
          (G := (ofConcrete S).deliver v m e) (fun j c c' hj hl h => ih m (by omega) j e c c' hj hl h)
          _ c1 c' e1 he
        refine ⟨this.1, ?_⟩
        rw [this.2, e3, e2, nestIn_eq]
        rfl

theorem react_link (v : Valuation) (r depth : Nat) (e : Nat) (n : Nat) (hd : n ≤ depth) : ∀ (m : Nat), n ≤ m →
    ∀ (i : Nat) (c c' : Cfg), i < S.length → c.st.length = S.length →
      Concrete.react S v n i e c = some c' → c'.st.length = S.length ∧
      (absW c', c'.seen) = ((ofConcrete S).at r).visitA ⟨e, v⟩ depth m (absW c, c.seen) i := by
  induction n with
  | zero => intro m _ i c c' _ _ h; simp [Concrete.react] at h
  | succ n ih =>
    intro m hm i c c' hi hl he
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Concrete.react] at he
    split at he
    · next hs =>
      simp only [Sys.visitA, (memb_iff _ _).1 hs, if_true]
      rw [← Option.some.inj he]; exact ⟨hl, rfl⟩
    · next hs =>
      have hs' : ¬ i ∈ c.seen := fun h => by rw [(memb_iff _ _).2 h] at hs; simp at hs
      simp only [Sys.visitA, hs', if_false]
      split at he
      · simp at he
      · next c1 h1 =>
        have hn := nested_link S (F := fun j c => Concrete.react S v n j e c)
          (G := ((ofConcrete S).at r).visitA ⟨e, v⟩ depth m)
          (fun j c c' hj hl h => ih (by omega) m (by omega) j c c' hj hl h) _
          { c with seen := i :: c.seen } c1 hl h1
        have hsend : SameSend S (Concrete.deliver S v n) ((ofConcrete S).sendA v depth) := by
          intro j e c c' hj hl h
          have := deliver_link S v n depth (by omega) j e { c with seen := [] } c' hj hl h
          refine ⟨this.1, ?_⟩
          unfold Sys.sendA
          rw [if_pos (by simpa [ofConcrete] using hj)]
          exact congrArg Prod.fst this.2
        obtain ⟨e1, e2, e3⟩ := fire_link S v hsend i e c1 c' hi hn.1 he
        refine ⟨e1, ?_⟩
        have hnest : ((ofConcrete S).at r).nest (absW c).1 i =
            (Concrete.current S c.st i).nested.filterMap (fun a => Concrete.indexOf a S) :=
          nestIn_eq S i (Concrete.stateAt c.st i)
        rw [hnest]
        have hn2 := hn.2
        change _ = List.foldl _ (absW c, i :: c.seen) _ at hn2
        rw [← hn2, e2, e3, sendA_at]
        rfl

theorem step_link (fuel depth : Nat) (hd : fuel ≤ depth) (st : List Nat) (l : Concrete.Letter)
    (st' out : List Nat) (hl : st.length = S.length) (h : Concrete.step S fuel st l = some (st', out)) :
    st'.length = S.length ∧ (ofConcrete S).stepF (entryOf S) depth ⟨l.1, l.2⟩ (Concrete.stateAt st) =
      (Concrete.stateAt st', out) := by
  unfold Concrete.step at h
  unfold Sys.stepF
  cases hr : Concrete.root l.1 S with
  | none =>
    have hr' : entryOf S l.1 = none := hr
    rw [hr] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    simp only [hr', h.1.symm, h.2.symm]
    exact ⟨hl, trivial⟩
  | some r =>
    have hr' : entryOf S l.1 = some r := hr
    rw [hr] at h
    simp only [hr']
    simp only at h
    split at h
    · simp at h
    · next c hc =>
      have := react_link S l.2 r depth l.1 fuel hd depth hd r ⟨st, [], []⟩ c (root_lt _ S r hr) hl hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      exact ⟨this.1, (congrArg Prod.fst this.2).symm⟩

/-- A letter of the simulator as an input of the model. -/
def toInput (l : Concrete.Letter) : Input Nat Valuation := ⟨l.1, l.2⟩

theorem start_link : (ofConcrete S).startConfig = Concrete.stateAt (Concrete.startStates S) := by
  have : ∀ (S : System) (i : Nat), (Concrete.automatonAt S i).start = Concrete.stateAt (S.map (·.start)) i := by
    intro S
    induction S with
    | nil => intro i; rfl
    | cons A S ih => intro i; cases i with
      | zero => rfl
      | succ i => exact ih i
  funext i; exact this S i

/-- The model of the general theorem gives the outputs of the simulator, for any system. -/
theorem outputs_link (fuel depth : Nat) (hd : fuel ≤ depth) (w : List Concrete.Letter)
    (outs : List (List Nat)) (h : Concrete.outputs S fuel w = some outs) :
    ((ofConcrete S).runF (entryOf S) depth (w.map toInput) (ofConcrete S).startConfig).map (·.2) = outs := by
  have key : ∀ (w : List Concrete.Letter) (st : List Nat) (outs : List (List Nat)), st.length = S.length →
      Concrete.run S fuel st w = some outs →
      ((ofConcrete S).runF (entryOf S) depth (w.map toInput) (Concrete.stateAt st)).map (·.2) = outs := by
    intro w
    induction w with
    | nil => intro st outs _ h; rw [← Option.some.inj h]; rfl
    | cons l w ih =>
      intro st outs hl h
      simp only [Concrete.run] at h
      split at h
      · simp at h
      · next st' out hs =>
        split at h
        · simp at h
        · next outs' hr =>
          have hstep := step_link S fuel depth hd st l st' out hl hs
          rw [← Option.some.inj h]
          simp only [List.map_cons, Sys.runF, toInput, hstep.2]
          exact congrArg _ (ih st' outs' hstep.1 hr)
  rw [start_link]
  exact key w _ outs (by simp [Concrete.startStates]) h

end

/-- For any system that passes the check, the product gives the outputs of the simulator. -/
theorem product_outputs (S : System) (a b : Nat) (rest : List Nat)
    (hc : fullCheck (ofConcrete S) (entryOf S) (eventsOf S) a b rest = true)
    (fuel depth : Nat) (hf : fuel ≤ depth) (hdepth : S.length + 4 ≤ depth)
    (w : List Concrete.Letter) (outs : List (List Nat)) (h : Concrete.outputs S fuel w = some outs) :
    let N := ofConcrete S
    let P := N.productF depth a b rest
    (P.run (entryOf S) N.startConfig (w.map toInput) P.start).map (·.2) = outs := by
  intro N P
  have h1 := equiv_of_check S a b rest hc depth hdepth (w.map toInput)
  have h2 := outputs_link S fuel depth hf w outs h
  rw [← h2]
  have := congrArg (List.map Prod.snd) h1
  simpa [List.map_map, Function.comp_def] using this

/-- The slot machine: the product A0 * A1 * A2 * A3 * A4 gives the outputs of the simulator on all words. -/
theorem jackpot_outputs (fuel depth : Nat) (hf : fuel ≤ depth) (hdepth : 9 ≤ depth)
    (w : List Concrete.Letter) (outs : List (List Nat))
    (h : Concrete.outputs Concrete.GameJackpot.sys fuel w = some outs) :
    let N := ofConcrete Concrete.GameJackpot.sys
    let P := N.productF depth 0 1 [2, 3, 4]
    (P.run (entryOf Concrete.GameJackpot.sys) N.startConfig (w.map toInput) P.start).map (·.2) = outs :=
  product_outputs Concrete.GameJackpot.sys 0 1 [2, 3, 4] (by decide +kernel) fuel depth hf hdepth w outs h

end Fsm.FullGame
