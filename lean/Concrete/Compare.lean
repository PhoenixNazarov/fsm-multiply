import Concrete.Semantics
/-!
# Comparison with the Kotlin simulator on random words

Not a proof.  `gen/Gen.kt words` writes random words and the outputs of the Kotlin class `StateAutomatons`
for a system and for its product; `compareFile` runs the functions of `Semantics.lean` on the same words.
It finds errors in the translation of the semantics and in the generated data.
-/

namespace Concrete

private def nums (s : String) : List Nat := (s.splitOn ",").filterMap String.toNat?

/-- `event:conditions that are true` -/
private def letter (s : String) : Letter :=
  match s.splitOn ":" with
  | [e, v] => let cs := nums v; (e.toNat!, fun c => cs.contains c)
  | _ => (0, fun _ => false)

/-- Compares all words of the file; prints and returns the number of differences. -/
def compareFile (name : String) (S P : System) (fuel : Nat) (path : System.FilePath) : IO Nat := do
  let mut words := 0
  let mut steps := 0
  let mut outs := 0
  let mut bad := 0
  for line in (← IO.FS.lines path) do
    let [w, o1, o2] := line.splitOn "|" | throw (IO.userError s!"bad line in {path}")
    let word := (w.splitOn ";").map letter
    let out1 := (o1.splitOn ";").map nums
    words := words + 1
    steps := steps + word.length
    outs := outs + (out1.map List.length).sum
    unless outputs S fuel word == some out1 do bad := bad + 1
    unless outputs P fuel word == some ((o2.splitOn ";").map nums) do bad := bad + 1
  IO.println s!"{name}: {words} words, {steps} steps, {outs} output events, {bad} differences"
  return bad

end Concrete
