import SmallMachine17262Classification
import SmallMachineZeroRuns

/-! # Transfer from 17262 to the other two starting phases

Deleting zero bits identifies the tick of 25803. Deleting one bit from
13173 leaves two possible lifts of each state, so three visits to the
same projected value force a repetition.
-/

namespace SmallMachine17262
open SmallMachineSlow SmallMachineFactors SmallMachineBound SmallMachineFamilies

private theorem factor25803 : Factor 25803 17262 0 :=
  checked (25803,17262,0) (by decide +kernel)

private theorem factor13173 : Factor 13173 17262 1 :=
  checked (13173,17262,1) (by decide +kernel)

theorem tick25803 (x : Nat) : tick 25803 x = tick 17262 x := by
  simpa using factor25803.tick_eq x

theorem run25803 (x t : Nat) : run 25803 x t = run 17262 x t := by
  simpa using factor25803.run_eq x t

theorem tick13173 (x : Nat) : tick 13173 x / 2 = tick 17262 (x/2) :=
  factor13173.tick_eq x

theorem run13173 (x t : Nat) : run 13173 x t / 2 = run 17262 (x/2) t :=
  factor13173.run_eq x t

/-- The times t, t+2 and t+4 all project to the same value at the
deadline for the high word. Two of the three low bits must coincide. -/
theorem repeat13173 (x : Nat) :
    ∃ i j, i < j ∧ j ≤ potential (x/2) + 4 ∧ run 13173 x i = run 13173 x j := by
  let t := potential (x/2)
  have pair (s : Nat) (hs : t ≤ s) :
      run 13173 x (s+2) / 2 = run 13173 x s / 2 := by
    rw [run13173, run13173, settles _ _ hs]
  have h₁ := pair t (Nat.le_refl _)
  have h₂ : run 13173 x (t+4) / 2 = run 13173 x (t+2) / 2 := pair (t+2) (by omega)
  by_cases a : run 13173 x t = run 13173 x (t+2)
  · exact ⟨t, t+2, by omega, by omega, a⟩
  by_cases b : run 13173 x t = run 13173 x (t+4)
  · exact ⟨t, t+4, by omega, Nat.le_refl _, b⟩
  exact ⟨t+2, t+4, by omega, Nat.le_refl _, by omega⟩

theorem family : ∀ c ∈ [13173,17262,25803], Cycles c := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · refine ⟨by decide +kernel, fun x => ?_⟩
    obtain ⟨i,j,lt,_,rep⟩ := repeat13173 x
    exact ⟨i,j,lt,rep⟩
  · exact ⟨by decide +kernel, fun x => ⟨potential x, potential x + 2, by omega,
      (settles x _ (Nat.le_refl _)).symm⟩⟩
  · refine ⟨by decide +kernel, fun x => ⟨potential x, potential x + 2, by omega, ?_⟩⟩
    rw [run25803, run25803, settles _ _ (Nat.le_refl _)]

/-- Preserve both the original audit and the previous 29-table census. -/
def remaining := SmallMachineZeroRuns.remaining.filter fun c => representative c != 17262
def remainingTargets := SmallMachineZeroRuns.remainingTargets.filter (· != 17262)

theorem census_update :
    SmallMachineZeroRuns.remaining.filter (fun c => representative c == 17262) =
      [13173,17262,25803] ∧
    remaining.length = 26 ∧ remainingTargets.length = 19 ∧
    (∀ c ∈ remaining, representative c ∈ remainingTargets) ∧
    (∀ c ∈ remainingTargets, c ∈ remaining ∧ representative c = c) := by
  decide +kernel

end SmallMachine17262
