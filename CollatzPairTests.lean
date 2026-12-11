import CollatzPairPascal
import CollatzPairCertificate
import CollatzPairOrder

/-!
# Finite consequences of the five Pascal rows, stated on words alone

A triangle beginning at k uses labels 0 through k+5. To bound the
seed for an n-pair prefix we test triangles through k=n-3, so only
three additional labels are needed. A nonzero prefix excludes the
algebraic zero path.
-/

namespace CollatzPairTests

open CollatzBalancedPairs CollatzPairWindows CollatzPairCarry CollatzPairPascal
  CollatzPairCertificate CollatzPairOrder CollatzHankelBox

variable {e : Nat → Nat} {n K : Nat}

/-- Removing the vanishing high groups one at a time. -/
private theorem high_zero (x b m : Nat) (small : x < 8^m)
    (zero : ∀ j, b ≤ j → j < m → x / 8^j % 8 = 0) : x < 8^b := by
  induction m with
  | zero => exact Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega))
  | succ m ih =>
    by_cases hb : b ≤ m
    · have lt : x / 8^m < 8 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
        (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact small)
      have eq := zero m hb (by omega)
      rw [Nat.mod_eq_of_lt lt] at eq
      have ne : 8^m ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
      exact ih ((Nat.div_eq_zero_iff.mp eq).resolve_left ne)
        (fun j hj lj => zero j hj (by omega))
    · exact Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega))

/-- Width K+2 is measured in groups of three binary digits. -/
theorem short_seed (bits : ∀ j < n, e j ≤ 1) (one : ∃ j < n, e j = 1)
    (band : ∀ k, K ≤ k → k+3 ≤ n → Triangle e 0 k) :
    ∃ w, Path w e n ∧ w 0 < 8^(K+2) := by
  obtain ⟨r,c,_⟩ := normal_form e n bits
  obtain ⟨j,hj,bit⟩ := one
  have pos : 0 < r (j+1) := by have := c.link j hj; omega
  have raw := c.small 0 (Nat.zero_le _)
  rw [modulus_zero] at raw
  refine ⟨r,c.toWindow.physical (by omega) hj pos,high_zero _ _ _ raw ?_⟩
  intro t ge lt
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
  rw [Nat.add_comm] at hk
  subst t
  have z := (middle_zero (band k (by omega) (by omega))).1
  rw [(digits c.toWindow 0 (k+2) (by omega)).1] at z
  omega

/-- A local imbalance is compulsory. No claim about infinite paths
is needed. If the bits are Boolean this examines only the first
284 labels, independently of the size of any realizing seed. -/
theorem defect (bits : ∀ j < 281, e j ≤ 1) (one : ∃ j < 281, e j = 1) :
    ∃ k, 11 ≤ k ∧ k ≤ 278 ∧ ¬ Triangle e 0 k := by
  apply Classical.byContradiction
  intro none
  have band (k : Nat) (lo : 11 ≤ k) (hi : k+3 ≤ 281) : Triangle e 0 k := by
    exact Classical.byContradiction (fun h => none ⟨k,lo,by omega,h⟩)
  obtain ⟨w,h,small⟩ := short_seed bits one band
  have := seed_bound h (Nat.le_refl _)
  omega

/-- A long band of agreement forces high rational recurrence order
in the label word itself. No unobserved integer occurs in this test. -/
theorem band_complexity (bits : ∀ j < n, e j ≤ 1) (one : ∃ j < n, e j = 1)
    (band : ∀ k, K ≤ k → k+3 ≤ n → Triangle e 0 k)
    (r b : Nat) (recurs : Recurs e r n) (width : 20*r/19 < 2^b) :
    n ≤ 20*r + 120*b + 18*(K+2) := by
  obtain ⟨w,h,small⟩ := short_seed bits one band
  have seed : w 0 < 2^(3*(K+2)) := by rw [Nat.pow_mul]; exact small
  have := linear_bound r (3*(K+2)) b h recurs seed width
  omega

open CollatzDescent CollatzDyadicGuard

/-! A witness from the two independent 40-pair searches.
Lean checks the trajectory and failure at the next pair. The claim
of minimality is a finite computation in CollatzPairChecks.py. -/

def exampleW : Nat → Nat
  | 0 => 1117236710262520746304448
  | j+1 => (9 * exampleW j + 7) / 8

def exampleBit (j : Nat) := (8 - exampleW j % 8) % 8

private def check : Nat → Bool
  | 0 => true
  | k+1 => check k && decide (exampleBit k ≤ 1 ∧
      8 * exampleW (k+1) = 9 * exampleW k + exampleBit k)

private theorem correct (m : Nat) (ok : check m = true) :
    ∀ j < m, exampleBit j ≤ 1 ∧ 8 * exampleW (j+1) = 9 * exampleW j + exampleBit j := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro j hj
    by_cases eq : j = m
    · subst j; exact ok.2
    · exact ih ok.1 j (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem forty :
    Path exampleW exampleBit 40 ∧
    run step 2234473420525041492608891 120 + 5 = 2 * 124235609576612512166696222 ∧
    ¬ ∃ v d, d ≤ 1 ∧ 8 * v = 9 * exampleW 40 + d := by
  have cert : check 40 = true ∧ exampleW 40 = 124235609576612512166696222 := by
    decide +kernel
  have rows := correct 40 cert.1
  have h : Path exampleW exampleBit 40 :=
    ⟨by decide, fun i hi => (rows i hi).1, fun i hi => (rows i hi).2⟩
  refine ⟨h, ?_, ?_⟩
  · have actual := (h.realize 40 (Nat.le_refl _)).1
    rw [cert.2] at actual
    exact actual
  · rw [cert.2]
    omega

end CollatzPairTests
