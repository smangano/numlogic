import TailReject
import SmallMachineRankLower

/-!
# State budgets for strict rankings on canonical binary words
-/

namespace SmallMachineRank.Depth
open SmallMachineRank.Heads

/-- A comparison read by a q-state two-tape machine and defining a
well-founded strict order on positive integers. Incomparability is allowed. -/
def Makes (q : ℕ) (R : Rel) : Prop :=
  (∃ D : Reader q, Tail.Presents D R) ∧ WellFounded (Edge R) ∧ Trans R

end SmallMachineRank.Depth
