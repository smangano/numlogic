import SmallMachineZeroClassification

/-! # The four fixed-point classifications in the three-state census -/

namespace SmallMachineZeroRuns
open SmallMachineSlow SmallMachineBound SmallMachineFamilies

theorem Classification.cycles {c : Nat} {P : Nat → Prop} {bound : Nat → Nat}
    (h : Classification c P bound) (hf : Flushes c) : Cycles c := by
  refine ⟨hf, fun x => ⟨bound x, bound x + 1, Nat.lt_succ_self _, ?_⟩⟩
  exact (h.settles x _ (Nat.le_refl _)).symm

theorem family : ∀ c ∈ [10257,13377,25902,28350], Cycles c := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl
  · exact class10257.cycles (by decide +kernel)
  · exact class13377.cycles (by decide +kernel)
  · exact class25902.cycles (by decide +kernel)
  · exact class28350.cycles (by decide +kernel)

/-- Preserve the historical 39 tables and 24 representatives as audit inputs. -/
def remaining := unresolved.filter fun c => ![17169,321,25902,28350].contains (representative c)
def remainingTargets := targets.filter fun c => ![17169,321,25902,28350].contains c

theorem census_update :
    unresolved.filter (fun c => representative c == 25902) = [10257,13377,25902] ∧
    unresolved.filter (fun c => representative c == 28350) = [28350] ∧
    remaining.length = 29 ∧ remainingTargets.length = 20 ∧
    (∀ c ∈ remaining, representative c ∈ remainingTargets) ∧
    (∀ c ∈ remainingTargets, c ∈ remaining ∧ representative c = c) := by
  decide +kernel

end SmallMachineZeroRuns
