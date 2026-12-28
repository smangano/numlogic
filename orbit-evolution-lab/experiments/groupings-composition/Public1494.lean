import OELGroupingExclusions
import Proof001

/-! Only the already public exclusion in the 14-state certificate is supplied.
The loop below concerns the abstract move graph. It is not an orbit query. -/

namespace Public1494
open SmallMachineSlow (run)
open SmallMachineRegular (width)
open OELGrouping OELGrouping.Exclusions

def moves : Word := [1, 0, -2]
def words : List Word := [[1, -2, -2, 1, 1, 1]]

theorem alphabet : Alphabet 1494 moves :=
  alphabet_of_tracks Test1494.tracks (by decide +kernel)

theorem avoids : Avoids 1494 words := by
  simpa [Avoids, words] using Test1494.excludes0

theorem six : (states words).length = 6 := by decide +kernel

theorem prices : Checked moves words 1 1 0 (fun _ => 0) := by decide +kernel

theorem public_bound (x t : Nat) : width (run 1494 x t) ≤ width x + t := by
  have := prices.bound alphabet avoids x t
  omega

/-- The all-gain loop survives the public restriction. The stronger 1/4
bound of Test1494.bound uses information from the original reader graph. -/
theorem lower {a b : Int} (h : Cycles.NoPositiveCycle (Edge moves words a b)) : b ≤ a := by
  let g := context words [1,1,1]
  have loop : Edge moves words a b g (b*1-a) g :=
    ⟨1, by decide, by decide +kernel, by decide +kernel, rfl⟩
  have := h (.cons loop (.nil _))
  omega

theorem no_quarter (d : Int) (p : Vertex words → Int) :
    ¬ Checked moves words 1 4 d p :=
  fun h => by have := lower h.potential.noPositiveCycle; omega

#print axioms public_bound
#print axioms no_quarter

end Public1494
