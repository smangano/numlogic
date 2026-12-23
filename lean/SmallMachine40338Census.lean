import SmallMachine13814Census
import SmallMachine40338Termination

/-! # The three-state census after 40338

Remove 40338 from the lists left after 13814. Family 034015 is now
closed. The previous lists are retained for replaying earlier checks.
-/

namespace SmallMachine40338Census
open SmallMachineBound SmallMachineFamilies

def remaining := SmallMachine13814Census.remaining.filter (· != 40338)
def remainingTargets := SmallMachine13814Census.remainingTargets.filter (· != 40338)

theorem census_update :
    SmallMachine13814Census.remaining.filter (fun c => !remaining.contains c) = [40338] ∧
    SmallMachine13814Census.remainingTargets.filter (fun c => !remainingTargets.contains c) =
      [40338] ∧
    remaining.length = 12 ∧ remainingTargets.length = 10 ∧
    remaining.Nodup ∧ remainingTargets.Nodup ∧
    (∀ c ∈ remaining, representative c ∈ remainingTargets) ∧
    (∀ c ∈ remainingTargets, c ∈ remaining ∧ representative c = c) := by
  decide +kernel

theorem all_removed : ∀ c ∈ SmallMachine17262.remaining, c ∉ remaining → Cycles c := by
  intro c hc h
  by_cases e : c = 40338
  · subst c
    exact SmallMachine40338.cycles
  · exact SmallMachine13814Census.all_removed c hc
      (fun prev => h (List.mem_filter.mpr ⟨prev, by simp [e]⟩))

end SmallMachine40338Census
