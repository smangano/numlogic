import SmallMachinePairCensus
import SmallMachine14247Termination
import SmallMachineMethodAudit

/-! # The three-state census after 14247

Table 14247 is the only member of family 035011. The two remaining
nonrepresentatives are the one-bit projections in SmallMachineFactors.
-/

namespace SmallMachine14247Census
open SmallMachineBound SmallMachineFamilies

def remaining := SmallMachinePairCensus.remaining.filter (· != 14247)
def remainingTargets := SmallMachinePairCensus.remainingTargets.filter (· != 14247)

theorem remaining_codes :
    remaining = [1494, 14031, 18015, 1611, 11286, 20358, 23643, 28707, 28724] ∧
    remainingTargets = [1494, 14031, 1611, 11286, 20358, 23643, 28724] ∧
    representative 18015 = 1494 ∧ representative 28707 = 1611 := by
  decide +kernel

theorem census_update :
    SmallMachinePairCensus.remaining.filter (fun c => !remaining.contains c) = [14247] ∧
    SmallMachinePairCensus.remainingTargets.filter (fun c => !remainingTargets.contains c) =
      [14247] ∧
    remaining.length = 9 ∧ remainingTargets.length = 7 ∧
    remaining.Nodup ∧ remainingTargets.Nodup ∧
    (∀ c ∈ remaining, representative c ∈ remainingTargets) ∧
    (∀ c ∈ remainingTargets, c ∈ remaining ∧ representative c = c) := by
  decide +kernel

/-- The surviving targets coincide with the parity-retaining group of
the original 24. See SmallMachineMethodAudit.parity_split for both cases. -/
theorem parity_group : remainingTargets = SmallMachineMethodAudit.retainedCodes ∧
    ∀ c ∈ remainingTargets, c ∈ targets := by
  decide +kernel

theorem all_removed : ∀ c ∈ SmallMachine17262.remaining, c ∉ remaining → Cycles c := by
  intro c hc h
  by_cases e : c = 14247
  · subst c
    exact SmallMachine14247.cycles
  · exact SmallMachinePairCensus.all_removed c hc
      (fun prev => h (List.mem_filter.mpr ⟨prev, by simp [e]⟩))

end SmallMachine14247Census
