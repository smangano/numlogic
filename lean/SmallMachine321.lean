import SmallMachine321Classification
import SmallMachineFamilies

/-! # Transfer the all-input repetition result to the other two starting phases -/

namespace SmallMachine321
open SmallMachineSlow SmallMachineBound SmallMachineFamilies SmallMachineDivergence

theorem no_escape : ¬ Diverges 321 := by
  rintro ⟨_, x, esc⟩
  let t := deadline x
  have rep (m : Nat) : run 321 x (t+m*2) = run 321 x t := by
    induction m with
    | zero => rw [Nat.zero_mul, Nat.add_zero]
    | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, settles x _ (Nat.le_add_right t _), ih]
  obtain ⟨u,beyond⟩ := esc (run 321 x t)
  have h := beyond (t+u*2) (by omega)
  rw [rep] at h
  exact (Nat.lt_irrefl _ h)

set_option maxHeartbeats 0 in
/-- The two certified routes preserve the existence of an escaping seed.
The exact cycles and deadline above concern table 321 alone. -/
theorem family : ∀ c ∈ [321,19278,28922], Cycles c := by
  have checked_routes : ∀ c ∈ [321,19278,28922],
      Flushes c ∧ c ∈ unresolved ∧ representative c = 321 := by decide +kernel
  intro c hc
  obtain ⟨hf,mem,eq⟩ := checked_routes c hc
  refine ⟨hf, fun x => ?_⟩
  apply Classical.byContradiction
  intro missing
  have nr : NoRepeat c x := fun i j lt rep => missing ⟨i,j,lt,rep⟩
  have div := (reduced mem).2.mp ⟨hf,x,nr.escapes⟩
  rw [eq] at div
  exact no_escape div

/-- Count the rosters after removing the 17169 and 321 families.
The historical inputs to both audits stay unchanged. -/
theorem census_update :
    unresolved.filter (fun c => representative c == 321) = [321,19278,28922] ∧
    (unresolved.filter (fun c => representative c != 17169 && representative c != 321)).length = 33 ∧
    (targets.filter (fun c => c != 17169 && c != 321)).length = 22 := by decide +kernel

end SmallMachine321
