import SmallMachine40338Census
import SmallMachine13815Price
import SmallMachine40374Price

/-! # The three-state census after 13815 and 40374

Remove 13815 and 40374 from the lists left after 40338. They are the two
start states of one scanner, and each is closed by a priced automaton
(`SmallMachine13815Price`, `SmallMachine40374Price`). Family 13815 is now
closed. The previous lists are retained for replaying earlier checks.
-/

namespace SmallMachinePairCensus
open SmallMachineBound SmallMachineFamilies

def remaining :=
  (SmallMachine40338Census.remaining.filter (· != 13815)).filter (· != 40374)
def remainingTargets :=
  (SmallMachine40338Census.remainingTargets.filter (· != 13815)).filter (· != 40374)

theorem census_update :
    SmallMachine40338Census.remaining.filter (fun c => !remaining.contains c) =
      [13815, 40374] ∧
    SmallMachine40338Census.remainingTargets.filter (fun c => !remainingTargets.contains c) =
      [13815, 40374] ∧
    remaining.length = 10 ∧ remainingTargets.length = 8 ∧
    remaining.Nodup ∧ remainingTargets.Nodup ∧
    (∀ c ∈ remaining, representative c ∈ remainingTargets) ∧
    (∀ c ∈ remainingTargets, c ∈ remaining ∧ representative c = c) := by
  decide +kernel

theorem all_removed : ∀ c ∈ SmallMachine17262.remaining, c ∉ remaining → Cycles c := by
  intro c hc h
  by_cases e1 : c = 13815
  · subst c
    exact SmallMachine13815Price.cycles
  by_cases e2 : c = 40374
  · subst c
    exact SmallMachine40374Price.cycles
  · exact SmallMachine40338Census.all_removed c hc
      (fun prev => h (List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨prev, by simp [e1]⟩, by simp [e2]⟩))

end SmallMachinePairCensus
