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
import ScannerStarts
import ShortCovers

/-!
# A common one-sixth growth bound for 1494, 14031 and 18015

Assemble the 86 long covers and the six short ones independently of
the starting state. Check their words against the graph's actual list,
including GGGG. The only code-specific step is the scanner renaming.
The result bounds growth and asserts no recurrence.
-/

namespace Sixth1494
open OELGrouping OELGrouping.Exclusions Guarded1494
open SmallMachineRegular (width)
open SmallMachineSlow (run)

private def HasCover (w : Word) : Prop :=
  ∃ rows, Prefix.initial 8 rows = true ∧ Prefix.valid w rows = true

private def entry {w : Word} {rows : List (List Nat)}
    (start : Prefix.initial 8 rows = true) (ok : Prefix.valid w rows = true) :
    {w : Word // HasCover w} := ⟨w, rows, start, ok⟩

open Covers in
private def longCovers : List {w : Word // HasCover w} :=
  [entry startsOne layersOne,
   entry R2.start R2.valid,
   entry R3.start R3.valid,
   entry R4.start R4.valid,
   entry R5.start R5.valid,
   entry R6.start R6.valid,
   entry R8.start R8.valid,
   entry R9.start R9.valid,
   entry R10.start R10.valid,
   entry R11.start R11.valid,
   entry R12.start R12.valid,
   entry R13.start R13.valid,
   entry R14.start R14.valid,
   entry R15.start R15.valid,
   entry R16.start R16.valid,
   entry R17.start R17.valid,
   entry R18.start R18.valid,
   entry R19.start R19.valid,
   entry R20.start R20.valid,
   entry R23.start R23.valid,
   entry R25.start R25.valid,
   entry R26.start R26.valid,
   entry R27.start R27.valid,
   entry R28.start R28.valid,
   entry R29.start R29.valid,
   entry R30.start R30.valid,
   entry R31.start R31.valid,
   entry R32.start R32.valid,
   entry R33.start R33.valid,
   entry R34.start R34.valid,
   entry R35.start R35.valid,
   entry R36.start R36.valid,
   entry R37.start R37.valid,
   entry R38.start R38.valid,
   entry R39.start R39.valid,
   entry R40.start R40.valid,
   entry R41.start R41.valid,
   entry R42.start R42.valid,
   entry R43.start R43.valid,
   entry R44.start R44.valid,
   entry R45.start R45.valid,
   entry R46.start R46.valid,
   entry R47.start R47.valid,
   entry R48.start R48.valid,
   entry R49.start R49.valid,
   entry R50.start R50.valid,
   entry R51.start R51.valid,
   entry R53.start R53.valid,
   entry R54.start R54.valid,
   entry R55.start R55.valid,
   entry R56.start R56.valid,
   entry R57.start R57.valid,
   entry R58.start R58.valid,
   entry R59.start R59.valid,
   entry R60.start R60.valid,
   entry R61.start R61.valid,
   entry R62.start R62.valid,
   entry R63.start R63.valid,
   entry R64.start R64.valid,
   entry R65.start R65.valid,
   entry R66.start R66.valid,
   entry R67.start R67.valid,
   entry R68.start R68.valid,
   entry R69.start R69.valid,
   entry R70.start R70.valid,
   entry R71.start R71.valid,
   entry R72.start R72.valid,
   entry R73.start R73.valid,
   entry R74.start R74.valid,
   entry R75.start R75.valid,
   entry R76.start R76.valid,
   entry R77.start R77.valid,
   entry R78.start R78.valid,
   entry R79.start R79.valid,
   entry R80.start R80.valid,
   entry R81.start R81.valid,
   entry R82.start R82.valid,
   entry R83.start R83.valid,
   entry R84.start R84.valid,
   entry R85.start R85.valid,
   entry R86.start R86.valid,
   entry R87.start R87.valid,
   entry R88.start R88.valid,
   entry R89.start R89.valid,
   entry R90.start R90.valid,
   entry R91.start R91.valid]

private theorem covered (w : Word) (hw : w ∈ forbidden) : HasCover w := by
  have ids : forbidden.filter (fun v => !shortWords.contains v) =
      longCovers.map Subtype.val := by decide +kernel
  by_cases short : w ∈ shortWords
  · exact shortCovers w short
  have mem : w ∈ longCovers.map Subtype.val := by
    rw [← ids]
    exact List.mem_filter.mpr ⟨hw, by simp [short]⟩
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp mem
  exact e.property

/-- Nine initial high bits and a low bit per move suffice on the entire list. -/
theorem verifiedFor {c : Nat} (hs : UsesScanner c) : AvoidsFrom c 143 forbidden := by
  have lengths : ∀ w ∈ forbidden, 9 + w.length ≤ 143 := by decide +kernel
  intro w hw x t hx
  obtain ⟨rows, start, ok⟩ := covered w hw
  exact Prefix.excludesFor hs start ok x t (Nat.le_trans (lengths w hw) hx)

/-- The graph gives the same allowance for every start of this scanner. -/
theorem boundFor {c : Nat} (hs : UsesScanner c) (x t : Nat) :
    6 * ((width (run c x t) : Int) - ↑(max (width x) 143)) ≤ (t : Int) + 41 := by
  simpa using upper.boundFrom (by decide) (crossing hs) (alphabet hs) (verifiedFor hs) x t

/-- Each code fixes the initial state of every scan. No restrictions on x or t. -/
theorem sharedBound {c : Nat} (hc : c ∈ [1494, 14031, 18015]) (x t : Nat) :
    6 * ((width (run c x t) : Int) - ↑(max (width x) 143)) ≤ (t : Int) + 41 :=
  boundFor (scanner hc) x t

/-- Original 1494 statements, now specializations of the shared certificate. -/
theorem verifiedAll : AvoidsFrom 1494 143 forbidden := verifiedFor baseScanner

theorem verifiedRemaining : AvoidsFrom 1494 143 remaining := by
  intro w hw
  exact verifiedAll w (List.mem_append.mpr (.inr (List.mem_filter.mp hw).1))

theorem bound (x t : Nat) :
    6 * ((width (run 1494 x t) : Int) - ↑(max (width x) 143)) ≤ (t : Int) + 41 :=
  sharedBound (c := 1494) (by decide) x t

#print axioms verifiedRemaining
#print axioms verifiedAll
#print axioms bound
#print axioms verifiedFor
#print axioms sharedBound
end Sixth1494
