import SmallMachine23649
import SmallMachineFamilies

/-! # Transfer eventual repetition through the two gates into 23649 -/

namespace SmallMachine23649
open SmallMachineSlow SmallMachineBound SmallMachineFamilies SmallMachineDivergence

theorem no_escape : ¬ Diverges 23649 := by
  rintro ⟨_, x, esc⟩
  obtain ⟨t, h⟩ := esc (2 ^ price 0 x)
  exact (Nat.not_lt_of_ge (Nat.le_of_lt (run_bound x t))) (h t (Nat.le_refl _))

/-- Exactly these three tables in the original unresolved list reduce to 23649. -/
theorem affected :
    unresolved.filter (fun c => representative c == 23649) = [11502,23649,28940] := by
  decide +kernel

/-- The gates transfer existence of an escaping input. We transfer
eventual repetition for every input, without identifying the prices. -/
theorem family : ∀ c ∈ [11502,23649,28940], Cycles c := by
  have checked_routes : ∀ c ∈ [11502,23649,28940],
      Flushes c ∧ c ∈ unresolved ∧ representative c = 23649 := by decide +kernel
  intro c hc
  obtain ⟨hf,mem,eq⟩ := checked_routes c hc
  refine ⟨hf, fun x => ?_⟩
  apply Classical.byContradiction
  intro missing
  have nr : NoRepeat c x := fun i j lt rep => missing ⟨i,j,lt,rep⟩
  have div := (reduced mem).2.mp ⟨hf,x,nr.escapes⟩
  rw [eq] at div
  exact no_escape div

end SmallMachine23649
