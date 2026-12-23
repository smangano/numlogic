import SmallMachineReturnCensus
import SmallMachine13814Termination

/-! # The three-state census after 13814

Remove only 13814. Its relative 40338 starts in a different state.
The previous lists are retained for replaying the original experiments.
-/

namespace SmallMachine13814Census
open SmallMachineBound SmallMachineFamilies

def remaining := SmallMachineReturnCensus.remaining.filter (· != 13814)
def remainingTargets := SmallMachineReturnCensus.remainingTargets.filter (· != 13814)

theorem census_update :
    SmallMachineReturnCensus.remaining.filter (fun c => !remaining.contains c) = [13814] ∧
    SmallMachineReturnCensus.remainingTargets.filter (fun c => !remainingTargets.contains c) =
      [13814] ∧
    remaining.length = 13 ∧ remainingTargets.length = 11 ∧
    remaining.Nodup ∧ remainingTargets.Nodup ∧
    (∀ c ∈ remaining, representative c ∈ remainingTargets) ∧
    (∀ c ∈ remainingTargets, c ∈ remaining ∧ representative c = c) ∧
    40338 ∈ remainingTargets := by
  decide +kernel

theorem all_removed : ∀ c ∈ SmallMachine17262.remaining, c ∉ remaining → Cycles c := by
  intro c hc h
  by_cases e : c = 13814
  · subst c
    exact SmallMachine13814.Sync.cycles
  · exact SmallMachineReturnCensus.all_removed c hc
      (fun prev => h (List.mem_filter.mpr ⟨prev, by simp [e]⟩))

end SmallMachine13814Census
