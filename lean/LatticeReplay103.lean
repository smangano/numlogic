import LatticeReplayTargets
import LatticeReplayQueue

namespace Lattice2465.Replay

def pairs103 : List (List Int) := [[-187,-234]]

theorem exhaustive103 : verify ⟨103, 65, 1385, pairs103⟩ (partition 11) = true := by
  rw [← queued_eq]
  native_decide

theorem counts103 (n : Nat) : Counts n 103 (binom n 2) := by
  simpa [pairs103] using certify103 exhaustive103 n

#print axioms exhaustive103
#print axioms counts103
end Lattice2465.Replay
