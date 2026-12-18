import LatticeReplayTargets
import LatticeReplayQueue
import LatticeExtraCatalog

namespace Lattice2465.Replay

private def control11 : Config := ⟨11, 7, 35, extraCatalog 11⟩
private def control19 : Config := ⟨19, 12, 295, extraCatalog 19⟩

theorem short11 : verify control11 (.split .job .seal) = true := by native_decide
theorem short19 : verify control19 (partition 5) = true := by native_decide

example : Counts 2 11 3 := certify11 short11 2
example : Counts 3 19 58 := certify19 short19 3
example : Counts 5 19 301 := certify19 short19 5

-- Both implementations of the partition must cover the same catalog.
example : verify control11 .job = true := by native_decide
example : verify control19 .job = true := by native_decide
example : queued control11 (.split .job .seal) = true := by native_decide
example : queued control19 (partition 8) = true := by native_decide
-- Pending job, unjustified early stop, omitted orbit, duplicate phase.
example : verify control11 (.split .hole .seal) = false := by native_decide
example : queued control11 (.split .hole .seal) = false := by native_decide
example : verify control11 (.split .seal .job) = false := by native_decide
example : verify { control11 with reps := [[-136]] } .job = false := by native_decide
example : verify { control11 with reps := [-17] :: control11.reps } .job = false :=
  by native_decide
-- The 65th witness is required.
example : covers 65 [⟨-1, -1, 2^64-1, true⟩] = false := by decide +kernel
example : covers 65 [⟨-1, -1, 2^64-1, true⟩, ⟨-2, -2, 2^64, true⟩] = true :=
  by decide +kernel

#print axioms longHeight
#print axioms longOdd
#print axioms longStart
#print axioms counts
#print axioms queued_eq
#print axioms certify11
#print axioms certify19
#print axioms certify84
#print axioms certify103
#print axioms short11
#print axioms short19

end Lattice2465.Replay
