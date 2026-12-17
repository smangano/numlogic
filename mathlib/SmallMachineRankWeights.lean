import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A near-mode binomial term

For k within one step above np and p at least 1/2, the kth term in
the binomial law is within a factor n+1 of every other term. This
gives log bounds without using an asymptotic factorial estimate.
-/
namespace SmallMachineRank.Entropy
open Finset

private def mass (p : ℝ) (n i : ℕ) : ℝ :=
  p^i * (1-p)^(n-i) * (n.choose i : ℝ)

private theorem total (p : ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), mass p n i = 1 := by
  unfold mass
  rw [← add_pow,add_sub_cancel,one_pow]

private theorem nn {p : ℝ} (hp : 0 < p) (hq : p < 1) (n i : ℕ) :
    0 ≤ mass p n i := by
  unfold mass
  have := sub_pos.mpr hq
  positivity

private theorem odds (p : ℝ) (n i : ℕ) (hi : i < n) :
    mass p n (i+1) * (((i:ℝ)+1)*(1-p)) =
    mass p n i * (((n:ℝ)-i)*p) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n i)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hi.le] at h
  unfold mass
  rw [pow_succ,show n-i = n-(i+1)+1 by omega,pow_succ (1-p)]
  calc
    _ = p^i * (1-p)^(n-(i+1)) * p * (1-p) * ((n.choose (i+1):ℝ)*((i:ℝ)+1)) := by ring
    _ = _ := by rw [h]; ring

private theorem near {p : ℝ} {n k : ℕ} (hp : 0 < p) (hq : p < 1) (half : 1-p ≤ p)
    (hk : k ≤ n) (a : (n:ℝ)*p ≤ k) (b : (k:ℝ) ≤ n*p+1) (i : ℕ) (hi : i ≤ n) :
    mass p n i ≤ ((n:ℝ)+1) * mass p n k := by
  have le : mass p n k ≤ ((n:ℝ)+1) * mass p n k :=
    le_mul_of_one_le_left (nn hp hq _ _) (by simp)
  rcases le_or_gt k i with ge|lt
  · induction i,ge using Nat.le_induction with
    | base => exact le
    | succ j hj ih =>
      have h := odds p n j (by omega)
      apply le_trans _ (ih (by omega))
      have jpos : 0 < ((j:ℝ)+1)*(1-p) := mul_pos (by positivity) (sub_pos.mpr hq)
      apply le_of_mul_le_mul_right _ jpos
      rw [h]
      apply mul_le_mul_of_nonneg_left _ (nn hp hq _ _)
      have kj : (k:ℝ) ≤ j := by exact_mod_cast hj
      linarith
  · cases k with
    | zero => omega
    | succ j =>
     have ij : i ≤ j := by omega
     induction ij using Nat.decreasingInduction with
     | self =>
      have h := odds p n j (by omega)
      have nj : (j:ℝ)+1 ≤ n := by exact_mod_cast hk
      have pos : 0 < ((n:ℝ)-j)*p := mul_pos (by linarith) hp
      apply le_of_mul_le_mul_right _ pos
      rw [← h,mul_assoc,mul_left_comm ((n:ℝ)+1)]
      apply mul_le_mul_of_nonneg_left _ (nn hp hq _ _)
      have h1 : 1-p ≤ ((n:ℝ)-j)*p := half.trans (le_mul_of_one_le_left hp.le (by linarith))
      exact mul_le_mul (by linarith) h1 (by linarith) (by positivity)
     | of_succ l hj ih =>
      have h := odds p n l (by omega)
      have jk : (l:ℝ)+1 ≤ j := by exact_mod_cast hj
      have jn : (l:ℝ)+1 ≤ n := by exact_mod_cast (show l+1 ≤ n by omega)
      rw [Nat.cast_succ] at b
      apply le_trans _ (ih (by omega) (by omega))
      apply le_of_mul_le_mul_right _ (mul_pos (show 0 < (n:ℝ)-l by linarith) hp)
      rw [← h]
      apply mul_le_mul_of_nonneg_left _ (nn hp hq _ _)
      linarith


/-- A probability bound within two polynomial factors of one. -/
theorem near_mode {p : ℝ} {n k : ℕ} (hp : 0 < p) (hq : p < 1) (half : 1-p ≤ p)
    (hk : k ≤ n) (a : (n:ℝ)*p ≤ k) (b : (k:ℝ) ≤ n*p+1) :
    (p^k * (1-p)^(n-k)) * (n.choose k : ℝ) ≤ 1 ∧
    1 ≤ ((n:ℝ)+1)^2 * ((p^k * (1-p)^(n-k)) * (n.choose k : ℝ)) := by
  constructor
  · have h := single_le_sum (s:=range (n+1)) (f:=mass p n) (fun i _ => nn hp hq n i)
      (mem_range.mpr (Nat.lt_succ_of_le hk))
    rwa [total] at h
  · have h := sum_le_card_nsmul (range (n+1)) (mass p n) (((n:ℝ)+1) * mass p n k)
      (fun i hi => near hp hq half hk a b i (Nat.le_of_lt_succ (mem_range.mp hi)))
    rw [total,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← mul_assoc,← sq] at h
    exact h

end SmallMachineRank.Entropy
