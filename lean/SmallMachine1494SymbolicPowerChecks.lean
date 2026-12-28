import SmallMachine1494SymbolicPowerCheck
import SmallMachine1494SymbolicFilter16

/-!
# Small controls for the power-conflict checker

These are tests of a necessary finite filter. A pass makes no assertion
about the existence of a lift.
-/

namespace SmallMachine1494Symbolic.Power
open SmallMachine1494Lift

/-- The old checker finds no conflicting pair among the four cuts.
Repeating the whole block 021 first reaches the dead state at copy four.
The resulting edge between cuts 0 and 3 rules out a one-color reader. -/
theorem fourthCopy :
    ((List.range 4).all fun i => (List.range 4).all fun j =>
      !Merge.apart step16 18 [0,2,1] i j) = true ∧
    ((List.range 5).map fun n =>
      (List.replicate n [0,2,1]).flatten.foldl step16 0) = [0,30,646,6114,18] ∧
    check step16 18 [0,2,1] 1 (.finish [[0],[3]]) = true := by
  decide +kernel

/-- Bit 3 in row 0 is justified. Adding the spurious edge (0,1)
invalidates the cache, even though the proof never consults it. -/
theorem cacheControl :
    cachedCheck step16 18 [0,2,1] 1 (.finish [[0],[3]]) [8] = true ∧
    cachedCheck step16 18 [0,2,1] 1 (.finish [[0],[3]]) [10] = false := by
  decide +kernel

/-- The shorter of the two ordinary survivors. The equal colors of
one ordinary assignment at cuts 54 and 56 cannot occur in a reader.
The intervening 30 can be deleted or doubled in the filter. The third
copy in the same context reaches the dead state. -/
def survivor : List Tag :=
  [1,2,3,3,2,3,2,1,0,2,0,2,3,0,3,0,2,1,2,0,0,2,3,3,0,0,2,1,0,0,0,2,2,3,3,3,2,3,2,3,0,0,2,1,2,2,1,0,2,2,3,0,3,0,3,0,0,0,2,1,0,2,1,2,0,2,3,2,3,3,0,0,0,0,2,0,0,2,1,0,0,2,3]

theorem thirdCopy :
    (survivor.drop 54).take 2 = [3,0] ∧
    ((List.range 4).map fun n =>
      (survivor.take 54 ++ (List.replicate n [3,0]).flatten ++ survivor.drop 56).foldl
        step16 0) = [6838,6838,6838,18] := by
  decide +kernel

theorem forced_distinction {r : Nat} {c : Nat → Fin r}
    (powers : ∀ i j, i ≤ j → j ≤ survivor.length → c i = c j →
      ∀ n, LiftDepth 16 (survivor.take i ++
        (List.replicate n ((survivor.drop i).take (j-i))).flatten ++ survivor.drop j)) :
    c 54 ≠ c 56 :=
  apart_sound depth16_accepted powers (by decide +kernel)

end SmallMachine1494Symbolic.Power
