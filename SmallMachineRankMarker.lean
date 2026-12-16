import SmallMachineRankZeros

/-! A block of ones on the longer track beyond the last bit of the seed. -/
namespace SmallMachineRank.Low
open SmallMachineRegular SmallMachineU.EnvelopeLower

def Mark (q x y : Nat) : Prop :=
  ∃ a b : List Bool, bits y = a ++ List.replicate q true ++ b ∧ width x ≤ a.length

end SmallMachineRank.Low
