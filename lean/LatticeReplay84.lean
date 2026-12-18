import LatticeReplayTargets
import LatticeReplayQueue

namespace Lattice2465.Replay

def pairs84 : List (List Int) :=
  [[-461,-527], [-903,-1117], [-907,-934], [-1012,-1033], [-1134,-1511]]

theorem exhaustive84 : verify ⟨84, 53, 8460, pairs84⟩ (partition 16) = true := by
  rw [← queued_eq]
  native_decide

theorem counts84 (n : Nat) : Counts n 84 (5 * binom n 2) := by
  have count := certify84 exhaustive84 n
  have size : (pairs84.map fun xs => binom n xs.length).sum = 5 * binom n 2 := by
    simp only [pairs84, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
      List.sum_cons, List.sum_nil, Nat.reduceAdd]
    omega
  exact size ▸ count

#print axioms exhaustive84
#print axioms counts84
end Lattice2465.Replay
