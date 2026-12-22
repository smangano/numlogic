import SmallMachine17262
import SmallMachineAlternatingTail
import SmallMachine10134

/-!
# Five tables covered by the alternating-tail and tile proofs

Deleting one low bit from 2469 or two from 14235 gives the dynamics of
10134 on the remaining bits. A bound on the projected values therefore
bounds the whole orbit even if the deleted bits keep changing.
-/

namespace SmallMachineTableCensus
open SmallMachineSlow SmallMachineFactors SmallMachineBound SmallMachineFamilies

private theorem factor2469 : Factor 2469 10134 1 :=
  checked (2469,10134,1) (by decide +kernel)

private theorem factor14235 : Factor 14235 10134 2 :=
  checked (14235,10134,2) (by decide +kernel)

theorem run2469 (x t : Nat) : run 2469 x t / 2 = run 10134 (x/2) t :=
  factor2469.run_eq x t

theorem run14235 (x t : Nat) : run 14235 x t / 4 = run 10134 (x/4) t :=
  factor14235.run_eq x t

/-- If the high part is at most b, the full value is at most (b+1)·2^n−1. -/
theorem cycles_of_factor {c d n : Nat} (f : Factor c d n)
    (bounded : ∀ x, ∃ b, ∀ t, run d x t ≤ b) : Cycles c := by
  refine ⟨?_, fun x => repeat_of_bounded ?_⟩
  · obtain ⟨_, rows, _⟩ := f
    exact rows.1
  · obtain ⟨b, hb⟩ := bounded (x / 2^n)
    refine ⟨b * 2^n + 2^n - 1, fun t => ?_⟩
    apply (Nat.div_le_iff_le_mul (Nat.two_pow_pos n)).mp
    rw [f.run_eq]
    exact hb t

theorem cycles2469 : Cycles 2469 :=
  cycles_of_factor factor2469 SmallMachine10134.bounded

theorem cycles14235 : Cycles 14235 :=
  cycles_of_factor factor14235 SmallMachine10134.bounded

theorem family : ∀ c ∈ [2469,9450,10134,14235,14252], Cycles c := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact cycles2469
  · exact SmallMachineAlternatingTail.family 9450 (by decide)
  · exact SmallMachine10134.cycles
  · exact cycles14235
  · exact SmallMachineAlternatingTail.family 14252 (by decide)

/-- Keep the previous census intact and remove exactly the three newly
settled representatives and their two additional starting phases. -/
def remaining := SmallMachine17262.remaining.filter fun c =>
  ![9450,10134,14252].contains (representative c)

def remainingTargets := SmallMachine17262.remainingTargets.filter fun c =>
  ![9450,10134,14252].contains c

theorem census_update :
    SmallMachine17262.remaining.filter (fun c => !remaining.contains c) =
      [2469,9450,10134,14235,14252] ∧
    SmallMachine17262.remainingTargets.filter (fun c => !remainingTargets.contains c) =
      [9450,10134,14252] ∧
    remaining.length = 21 ∧ remainingTargets.length = 16 ∧
    remaining.Nodup ∧ remainingTargets.Nodup ∧
    (∀ c ∈ remaining, representative c ∈ remainingTargets) ∧
    (∀ c ∈ remainingTargets, c ∈ remaining ∧ representative c = c) := by
  decide +kernel

end SmallMachineTableCensus
