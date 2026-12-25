import SmallMachine1494Sandwich

/-!
Run with lake env lean experiments/Replay1494Stay.lean after lake build.
Reproduce one row of Claude's qstay-rule.log, without testing maximality.
All numerical checks here are executable examples. The theorems in the
library are independent of this file.
-/

open SmallMachine1494Stay SmallMachine1494Psi SmallMachine1494Top SmallMachineSlow

private def witness : List State :=
  "CACAAAAAAAAAACAAAAAAAAAACBBBBBAAABAAAAAABAAAA".toList.map
    (fun c => if c == 'C' then 2 else if c == 'B' then 1 else 0)

private def firstMiss (w : List State) (limit : Nat) : Option Nat :=
  (List.range limit).find? fun k =>
    let v := orbit w k
    v.isEmpty || v.length + arrival k != w.length + 1 + k

private def y : Nat := run 1494 (SmallMachine1494Psi.row witness) (54-46)

private def firstWrongMove (x limit : Nat) : Option Nat :=
  (List.range limit).find? fun j =>
    let a := width (run 1494 x j)
    let b := width (run 1494 x (j+1))
    if shrink j then b + 2 != a else b != a + 1

#guard witness.length == 45
#guard firstMiss witness 167 == some 166
#guard arrival 166 == 143
#guard (orbit witness 166).length == 65
#guard witness.length + 1 + 166 - (orbit witness 166).length == 147
#guard SmallMachine1494Psi.row witness == 4103551681969858
#guard y == 16429724454726181 && width y == 54
#guard firstWrongMove y 90 == some 89

#print axioms SmallMachine1494Psi.cycles_iff_words
#print axioms SmallMachine1494Stay.wordStay_iff
#print axioms SmallMachine1494Stay.lower
#print axioms SmallMachine1494Stay.restart
#print axioms SmallMachine1494Stay.upper_bound
#print axioms SmallMachine1494Stay.linear_iff
