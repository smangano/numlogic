import SmallMachineRegular
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Uniform averages on binary frames

The average includes zero and all shorter canonical words. Splitting by
the low bit describes a scanner step. Splitting by the high bit bounds
the mean number of high zeros introduced by padding.
-/

namespace SmallMachineConservation
open SmallMachineRegular (width)

noncomputable def avg (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ x ∈ Finset.range (2^n), f x) / (2:ℝ)^n

theorem avg_zero (f : ℕ → ℝ) : avg 0 f = f 0 := by
  simp [avg]

private theorem sum_pairs (m : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ Finset.range (2*m), f x) =
    (∑ x ∈ Finset.range m, f (2*x)) + ∑ x ∈ Finset.range m, f (2*x+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    abel

theorem avg_succ (n : ℕ) (f : ℕ → ℝ) :
    avg (n+1) f = (avg n (fun x => f (2*x)) + avg n (fun x => f (2*x+1))) / 2 := by
  unfold avg
  rw [Nat.pow_succ, Nat.mul_comm, sum_pairs, pow_succ, ← add_div, div_div]

theorem avg_const (n : ℕ) (a : ℝ) : avg n (fun _ => a) = a := by
  rw [avg, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_div_cancel_left₀ a (by positivity)]

theorem avg_add (n : ℕ) (f g : ℕ → ℝ) :
    avg n (fun x => f x + g x) = avg n f + avg n g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

theorem avg_sub (n : ℕ) (f g : ℕ → ℝ) :
    avg n (fun x => f x - g x) = avg n f - avg n g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

theorem avg_le {n : ℕ} {f g : ℕ → ℝ} (h : ∀ x, x < 2^n → f x ≤ g x) :
    avg n f ≤ avg n g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx => h x (Finset.mem_range.mp hx))
    (by positivity)

theorem avg_mul (n : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    avg n (fun x => f x * a) = avg n f * a := by
  induction n generalizing f with
  | zero => rw [avg_zero, avg_zero]
  | succ n ih =>
    rw [avg_succ, avg_succ n f, ih, ih, ← add_mul, div_mul_eq_mul_div]

theorem abs_avg_le (n : ℕ) (f : ℕ → ℝ) :
    |avg n f| ≤ avg n (fun x => |f x|) := by
  unfold avg
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^n)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

/-- High zero cells in the low n-bit frame. The all-zero frame has n of them. -/
def pad (n x : ℕ) : ℕ := n - width (x % 2^n)

theorem width_le_iff (x n : ℕ) : width x ≤ n ↔ x < 2^n := by
  induction n generalizing x with
  | zero =>
    rw [width]
    split <;> simp_all
  | succ n ih =>
    by_cases h : x = 0
    · rw [h, width, if_pos rfl]
      exact iff_of_true (Nat.zero_le _) (Nat.pow_pos (by decide))
    rw [width, if_neg h, Nat.succ_le_succ_iff, ih, Nat.pow_succ]
    omega

theorem avg_halves (n : ℕ) (f : ℕ → ℝ) :
    avg (n+1) f = (avg n f + avg n (fun x => f (2^n + x))) / 2 := by
  unfold avg
  rw [Nat.pow_succ, Nat.mul_two, Finset.sum_range_add, pow_succ, ← add_div, div_div]

/-- The lower half needs one more padding cell, the upper half needs none. -/
theorem avg_pad (n : ℕ) : avg n (fun x => (pad n x : ℝ)) ≤ 1 := by
  induction n with
  | zero => simp [avg_zero, pad]
  | succ n ih =>
    have lo : avg n (fun x => (pad (n+1) x : ℝ)) ≤
        avg n (fun x => (pad n x : ℝ) + 1) := by
      apply avg_le
      intro x hx
      have h : x < 2^(n+1) := by rw [Nat.pow_succ]; omega
      simp only [pad, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hx]
      have hw := (width_le_iff x n).mpr hx
      rw [show n + 1 - width x = n - width x + 1 by omega, Nat.cast_add, Nat.cast_one]
    have hi : avg n (fun x => (pad (n+1) (2^n + x) : ℝ)) ≤ avg n (fun _ => 0) := by
      apply avg_le
      intro x hx
      have h : 2^n + x < 2^(n+1) := by rw [Nat.pow_succ]; omega
      have hw : ¬ width (2^n + x) ≤ n := by rw [width_le_iff]; omega
      simp only [pad, Nat.mod_eq_of_lt h, Nat.sub_eq_zero_of_le (by omega :
        n + 1 ≤ width (2^n + x)), Nat.cast_zero, le_refl]
    rw [avg_halves]
    rw [avg_add, avg_const] at lo
    rw [avg_const] at hi
    linarith

end SmallMachineConservation
