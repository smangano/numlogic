import SmallMachineTableCensus
import SmallMachine23649Family
import SmallMachine13820Cycles

/-! # Update the post-10134 census with 23649 and 13820 -/

namespace SmallMachineRunCensus
open SmallMachineFamilies SmallMachineBound

def remaining := SmallMachineTableCensus.remaining.filter fun c =>
  ![13820,23649].contains (representative c)

def remainingTargets := SmallMachineTableCensus.remainingTargets.filter fun c =>
  ![13820,23649].contains c

theorem census_update :
    SmallMachineTableCensus.remaining.filter (fun c => !remaining.contains c) =
      [11502,13820,23649,28940] ∧
    SmallMachineTableCensus.remainingTargets.filter (fun c => !remainingTargets.contains c) =
      [13820,23649] ∧
    remaining.length = 17 ∧ remainingTargets.length = 14 ∧
    remaining.Nodup ∧ remainingTargets.Nodup ∧
    (∀ c ∈ remaining, representative c ∈ remainingTargets) ∧
    (∀ c ∈ remainingTargets, c ∈ remaining ∧ representative c = c) ∧
    14247 ∈ remainingTargets ∧ 40554 ∈ remainingTargets := by
  decide +kernel

/-- This includes both projections from 10134 and the two gates into
23649. Changing the initial state on 13820 gives no automatic transfer. -/
theorem all_removed : ∀ c ∈ SmallMachine17262.remaining, c ∉ remaining → Cycles c := by
  have checked : ∀ c ∈ SmallMachine17262.remaining, c ∉ remaining →
      c ∈ [2469,9450,10134,14235,14252] ∨ c ∈ [11502,23649,28940] ∨ c = 13820 := by
    decide +kernel
  intro c hc h
  rcases checked c hc h with first | second | rfl
  · exact SmallMachineTableCensus.family c first
  · exact SmallMachine23649.family c second
  · exact SmallMachine13820.cycles

end SmallMachineRunCensus
