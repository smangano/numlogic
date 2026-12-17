import SmallMachineRankParity
import SmallMachineRankBallot
import SmallMachineRankShiftCount
import SmallMachineRankChoose
import SmallMachineRankNumeric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# An upper bound for failure of numerical descent

It suffices to demand no descent at the final tick. The sharp affine
error forces the odd weight to be within one of the expansion threshold.
Distinct n-bit seeds have distinct length-n parity words.
-/
namespace SmallMachineRank.Entropy
open SmallMachineRegular SmallMachineFiveArithmetic Low

/-- A positive n-bit seed with a nondecreasing endpoint must pay for
all but at most one bit of the denominator with its odd ticks. -/
theorem numeric_weight {x n : ℕ} (pos : 0 < x) (size : width x = n)
    (last : x ≤ Nat.repeat (rule false) n x) :
    2^n ≤ 2 * 3^tailOdds x n := by
  have low : 2^(n-1) ≤ x := by
    by_contra! small
    have le := width_mono (show x ≤ 2^(n-1)-1 by omega)
    rw [SmallMachineU.mersenne_width_input] at le
    have := width_pos.mpr pos
    omega
  have err : tailError x n ≤ 3^tailOdds x n * x := by
    have e := tail_error_sharp x n
    rcases Nat.eq_zero_or_pos (tailOdds x n) with h|h
    · rw [h,Nat.pow_zero,Nat.sub_zero,Nat.one_mul] at e
      omega
    have le : 2^(n-tailOdds x n) ≤ x :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) low
    exact le_trans (Nat.le_add_right _ _) (le_trans e (Nat.mul_le_mul_left _ le))
  apply Nat.le_of_mul_le_mul_right _ pos
  have le := Nat.mul_le_mul_left (2^n) last
  rw [tail_affine] at le
  rw [Nat.mul_assoc]
  omega

/-- This estimate applies to every subfamily of n-bit seeds with
nondecreasing endpoints, in particular to every cutoff and all-prefix
version of the numerical test. -/
theorem numeric_upper (n : ℕ) (s : Finset ℕ)
    (good : ∀ x ∈ s, 0 < x ∧ width x = n ∧ x ≤ Nat.repeat (rule false) n x) :
    s.card ≤ ∑ k ∈ (Finset.range (n+1)).filter (fun k => 2^n ≤ 3^(k+1)), n.choose k := by
  let I := (Finset.range (n+1)).filter (fun k => 2^n ≤ 3^(k+1))
  have small (x : ℕ) (hx : x ∈ s) : x < 2^n := by
    obtain ⟨pos,size,_⟩ := good x hx
    have := width_pos.mpr pos
    exact Nat.lt_pow_two_of_testBit x fun i hi =>
      (SmallMachineU.top x (n-1) (by omega)).2 i (by omega)
  calc
    _ ≤ (I.biUnion (level n)).card := by
      apply Finset.card_le_card_of_injOn (fun x => parity x n)
      · intro x hx
        obtain ⟨pos,size,last⟩ := good x hx
        refine Finset.mem_biUnion.mpr ⟨tailOdds x n,?_,mem_level.mpr
          ⟨parity_length _ _,parity_count _ _⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.lt_succ_of_le (tailOdds_le x n)),?_⟩
        rw [Nat.pow_succ']
        exact le_trans (numeric_weight pos size last)
          (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3))
      · intro x hx y hy eq
        have e := (parity_iff x y n).mp eq
        rwa [Nat.mod_eq_of_lt (small x hx),Nat.mod_eq_of_lt (small y hy)] at e
    _ ≤ ∑ k ∈ I, (level n k).card := Finset.card_biUnion_le
    _ = _ := by simp only [card_level,I]

/-- The endpoint bound in terms of exactly the failure set and
threshold weight used in the counting lower bound. -/
theorem numeric_failures (cut n : ℕ) :
    (failures Numeric.R cut n).card ≤ 5 * n.choose (threshold n) := by
  apply le_trans _ (tail_bound n)
  apply numeric_upper
  intro x hx
  obtain ⟨size,high,no_drop⟩ := mem_failures.mp hx
  have pos : 0 < x := Nat.lt_of_le_of_lt (Nat.zero_le cut) (high 0 (Nat.zero_le n))
  have hn : 0 < n := size ▸ width_pos.mpr pos
  exact ⟨pos,size,Nat.le_of_not_lt (no_drop n hn (le_refl n))⟩

end SmallMachineRank.Entropy
