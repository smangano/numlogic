import Conditional
import Long2
import Long3
import Long4
import Long5
import Long6
import Long8
import Long9
import Long10
import Long11
import Long12
import Long13
import Long14
import Long15
import Long16
import Long17
import Long18
import Long19
import Long20
import Long23
import Long25
import Long26
import Long27
import Long28
import Long29
import Long30
import Long31
import Long32
import Long33
import Long34
import Long35
import Long36
import Long37
import Long38
import Long39
import Long40
import Long41
import Long42
import Long43
import Long44
import Long45
import Long46
import Long47
import Long48
import Long49
import Long50
import Long51
import Long53
import Long54
import Long55
import Long56
import Long57
import Long58
import Long59
import Long60
import Long61
import Long62
import Long63
import Long64
import Long66
import Long67
import Long68
import Long69
import Long70
import Long71
import Long72
import Long73
import Long74
import Long75
import Long76
import Long77
import Long78
import Long79
import Long81
import Long82
import Long83
import Long84
import Long85
import Long86
import Long87
import Long89
import Long90
import Long91

/-!
# The unconditional one-sixth width bound for 1494

The 91 words are listed in SixthWords. The pilot in Conditional proved
nine of them and reduced the width bound to the other 82. Here we attach
a proof to each of those 82 words, in their original order. Equality of
the lists checks the actual words, independently of the record numbers.

This is the upper bound in §6 of notes/1494-speed.md with the allowance
from the literal move graph. It permits growth and asserts no recurrence.
-/

namespace Sixth1494
open OELGrouping OELGrouping.Exclusions
open SmallMachineRegular (width)
open SmallMachineSlow (run)

private structure Exclusion where
  word : Word
  proof : ∀ x t, 143 ≤ width x → trace 1494 x t ≠ word

/-- Each proof has its own sufficient starting width. -/
private def entry {W : Nat} {w : Word}
    (h : ∀ x t, W ≤ width x → trace 1494 x t ≠ w) (le : W ≤ 143) : Exclusion :=
  ⟨w, fun x t hx => h x t (Nat.le_trans le hx)⟩

private def additions : List Exclusion :=
  [entry Covers.exclude2 (by decide),
   entry Covers.exclude3 (by decide),
   entry Covers.exclude4 (by decide),
   entry Covers.exclude5 (by decide),
   entry Covers.exclude6 (by decide),
   entry Covers.exclude8 (by decide),
   entry Covers.exclude9 (by decide),
   entry Covers.exclude10 (by decide),
   entry Covers.exclude11 (by decide),
   entry Covers.exclude12 (by decide),
   entry Covers.exclude13 (by decide),
   entry Covers.exclude14 (by decide),
   entry Covers.exclude15 (by decide),
   entry Covers.exclude16 (by decide),
   entry Covers.exclude17 (by decide),
   entry Covers.exclude18 (by decide),
   entry Covers.exclude19 (by decide),
   entry Covers.exclude20 (by decide),
   entry Covers.exclude23 (by decide),
   entry Covers.exclude25 (by decide),
   entry Covers.exclude26 (by decide),
   entry Covers.exclude27 (by decide),
   entry Covers.exclude28 (by decide),
   entry Covers.exclude29 (by decide),
   entry Covers.exclude30 (by decide),
   entry Covers.exclude31 (by decide),
   entry Covers.exclude32 (by decide),
   entry Covers.exclude33 (by decide),
   entry Covers.exclude34 (by decide),
   entry Covers.exclude35 (by decide),
   entry Covers.exclude36 (by decide),
   entry Covers.exclude37 (by decide),
   entry Covers.exclude38 (by decide),
   entry Covers.exclude39 (by decide),
   entry Covers.exclude40 (by decide),
   entry Covers.exclude41 (by decide),
   entry Covers.exclude42 (by decide),
   entry Covers.exclude43 (by decide),
   entry Covers.exclude44 (by decide),
   entry Covers.exclude45 (by decide),
   entry Covers.exclude46 (by decide),
   entry Covers.exclude47 (by decide),
   entry Covers.exclude48 (by decide),
   entry Covers.exclude49 (by decide),
   entry Covers.exclude50 (by decide),
   entry Covers.exclude51 (by decide),
   entry Covers.exclude53 (by decide),
   entry Covers.exclude54 (by decide),
   entry Covers.exclude55 (by decide),
   entry Covers.exclude56 (by decide),
   entry Covers.exclude57 (by decide),
   entry Covers.exclude58 (by decide),
   entry Covers.exclude59 (by decide),
   entry Covers.exclude60 (by decide),
   entry Covers.exclude61 (by decide),
   entry Covers.exclude62 (by decide),
   entry Covers.exclude63 (by decide),
   entry Covers.exclude64 (by decide),
   entry Covers.exclude66 (by decide),
   entry Covers.exclude67 (by decide),
   entry Covers.exclude68 (by decide),
   entry Covers.exclude69 (by decide),
   entry Covers.exclude70 (by decide),
   entry Covers.exclude71 (by decide),
   entry Covers.exclude72 (by decide),
   entry Covers.exclude73 (by decide),
   entry Covers.exclude74 (by decide),
   entry Covers.exclude75 (by decide),
   entry Covers.exclude76 (by decide),
   entry Covers.exclude77 (by decide),
   entry Covers.exclude78 (by decide),
   entry Covers.exclude79 (by decide),
   entry Covers.exclude81 (by decide),
   entry Covers.exclude82 (by decide),
   entry Covers.exclude83 (by decide),
   entry Covers.exclude84 (by decide),
   entry Covers.exclude85 (by decide),
   entry Covers.exclude86 (by decide),
   entry Covers.exclude87 (by decide),
   entry Covers.exclude89 (by decide),
   entry Covers.exclude90 (by decide),
   entry Covers.exclude91 (by decide)]

theorem verifiedRemaining : AvoidsFrom 1494 143 remaining := by
  have ids : remaining = additions.map Exclusion.word := by decide +kernel
  intro w hw
  rw [ids] at hw
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw
  exact e.proof

/-- All 91 historical records, together with the separate GGGG exclusion. -/
theorem verifiedAll : AvoidsFrom 1494 143 forbidden :=
  allFrom verifiedRemaining

/-- For every natural number and time, including starts below 143 bits. -/
theorem bound (x t : Nat) :
    6 * ((width (run 1494 x t) : Int) - ↑(max (width x) 143)) ≤ (t : Int) + 41 :=
  bound_if verifiedRemaining x t

#print axioms verifiedRemaining
#print axioms verifiedAll
#print axioms bound
end Sixth1494
