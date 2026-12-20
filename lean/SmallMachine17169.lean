import SmallMachine17169Cert
import SmallMachine17169Arithmetic
import SmallMachineCostWindow

/-!
# Machine 17169: exact weighted tests and eventual repetition

The same score works for every delay at least two and both even gaps in
the grid. Five seeds refute both odd gaps for delays up to three. Transfer
the all-input conclusion through the previously certified reductions.
-/

namespace SmallMachine17169
open SmallMachineSlow SmallMachineBound SmallMachinePump SmallMachineCost
open SmallMachineWeightAudit SmallMachineFamilies SmallMachineDivergence

def score (y : Nat) := cost rule rule.root y

/-- Purely arithmetic statement for any sequence following the scalar rule. -/
theorem recurrence_cycles {f a : Nat → Nat} (hf : Equations f)
    (ha : ∀ n, a (n+1) = f (a n)) : ∃ i j, i < j ∧ a i = a j := by
  have agrees (n : Nat) : a n = run 17169 (a 0) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [ha, unique hf, ih, run]
  obtain ⟨i,j,lt,eq⟩ := cycles.2 (a 0)
  exact ⟨i,j,lt,(agrees i).trans (eq.trans (agrees j).symm)⟩

theorem window_score : WindowScore 4 (fun y => ↑(score y)) :=
  windowScore4 rule rfl (by decide)

/-- The credit certificate starts at threshold 4. Below it two ticks
always give zero, whose score is zero. Thus there is no threshold here. -/
theorem step_two (x : Nat) : score (run 17169 x 4) ≤ score (run 17169 x 2) := by
  rw [show 4 = 2 + 2 by rfl, run_add]
  by_cases hy : 4 ≤ run 17169 x 2
  · exact checked.drop x hy
  have small : ∀ y ∈ List.range 4, score (run 17169 y 2) = 0 := by decide +kernel
  rw [small _ (List.mem_range.mpr (Nat.lt_of_not_ge hy))]
  exact Nat.zero_le _

theorem nonincrease (x j : Nat) (hj : 2 ≤ j) :
    score (run 17169 x (j+2)) ≤ score (run 17169 x j) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm 2 m, Nat.add_assoc, run_add, run_add 17169 x m]
  exact step_two _

theorem even_gaps {j k : Nat} (hj : 2 ≤ j) (hk : k = 2 ∨ k = 4) :
    Drops 17169 j k (fun y => ↑(score y)) := by
  intro x _
  apply Int.ofNat_le.mpr
  rcases hk with rfl|rfl
  · exact nonincrease x j hj
  · exact Nat.le_trans (nonincrease x (j+2) (by omega)) (nonincrease x j hj)

set_option maxHeartbeats 0 in
/-- Complete classification on the original 64 settings for this table.
The eight open settings are j = 2 or 3 and h = 4. -/
theorem grid_iff {j k h : Nat} (hj : j ≤ 3) (hk : 1 ≤ k) (hk' : k ≤ 4)
    (hh : 1 ≤ h) (hh' : h ≤ 4) :
    (∃ p, WindowScore h p ∧ Drops 17169 j k p) ↔
      2 ≤ j ∧ h = 4 ∧ (k = 2 ∨ k = 4) := by
  constructor
  · rintro ⟨p,hp,drop⟩
    have larger : limit 17169 j < h := by
      apply Nat.lt_of_not_ge
      intro small
      exact excluded (by decide +kernel : 17169 ∈ targets) hj hk hk' hh small hp drop
    have shape : 2 ≤ j ∧ h = 4 := by
      unfold limit at larger
      split at larger
      · omega
      · simp at larger
        omega
    obtain ⟨delay,rfl⟩ := shape
    refine ⟨delay,rfl,?_⟩
    apply Classical.byContradiction
    intro odd
    exact odd_gaps_17169 hj (by omega) hp drop
  · rintro ⟨delay,rfl,gap⟩
    exact ⟨_,window_score,even_gaps delay gap⟩

/-- A computable bound on the entire tail, starting at tick two. -/
theorem tail_bound (x i : Nat) (hi : 2 ≤ i) :
    run 17169 x i < 2 ^ max (score (run 17169 x 2)) (score (run 17169 x 3)) := by
  have bound : score (run 17169 x i) ≤
      max (score (run 17169 x 2)) (score (run 17169 x 3)) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases base : i = 2 ∨ i = 3
      · rcases base with rfl|rfl
        · exact Nat.le_max_left ..
        · exact Nat.le_max_right ..
      have step := nonincrease x (i-2) (by omega)
      rw [Nat.sub_add_cancel hi] at step
      exact Nat.le_trans step (ih (i-2) (by omega) (by omega))
  exact Nat.lt_of_lt_of_le (cost_bound rule rule.root _)
    (Nat.pow_le_pow_right (by decide) bound)

theorem no_escape : ¬ Diverges 17169 := by
  rintro ⟨_, x, esc⟩
  obtain ⟨t, beyond⟩ := esc (2 ^ max (score (run 17169 x 2)) (score (run 17169 x 3)))
  exact Nat.lt_asymm (tail_bound x (max t 2) (by omega)) (beyond _ (by omega))

set_option maxHeartbeats 0 in
/-- The other two starting phases inherit nonescape, without claiming
that their window inequalities or cycles are the same. -/
theorem family : ∀ c ∈ [5022, 17169, 28935], Cycles c := by
  have checked_routes : ∀ c ∈ [5022, 17169, 28935],
      Flushes c ∧ c ∈ unresolved ∧ representative c = 17169 := by decide +kernel
  intro c hc
  obtain ⟨hf,mem,eq⟩ := checked_routes c hc
  refine ⟨hf, fun x => ?_⟩
  apply Classical.byContradiction
  intro missing
  have nr : NoRepeat c x := fun i j lt rep => missing ⟨i,j,lt,rep⟩
  have div := (reduced mem).2.mp ⟨hf,x,nr.escapes⟩
  rw [eq] at div
  exact no_escape div

/-- Keep the historical 24-machine roster intact for reproducibility. -/
theorem census_update :
    unresolved.filter (fun c => representative c == 17169) = [5022,17169,28935] ∧
    (unresolved.filter (fun c => representative c != 17169)).length = 36 ∧
    (targets.filter (· != 17169)).length = 23 := by decide +kernel

end SmallMachine17169
