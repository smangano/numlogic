import SmallMachineRankBallot

/-!
# Comparing the critical binomial coefficients at different widths

The critical weight is the least k with 2^n ≤ 3^k. The inequalities
3^5 ≤ 2^8 and 2^3 ≤ 3^2 keep its slope above one half and below one.
These two rational bounds suffice for uniform estimates on both the
upper tail and the cost of changing the width. No logarithms or
asymptotic approximations are needed.
-/

namespace SmallMachineRank.Entropy

private theorem grows (n : ℕ) : ∃ k : ℕ, 2^n ≤ 3^k :=
  ⟨n, Nat.pow_le_pow_left (by decide) n⟩

/-- The first weight which avoids multiplicative contraction. -/
def threshold (n : ℕ) : ℕ := Nat.find (grows n)

theorem threshold_pow (n : ℕ) : 2^n ≤ 3^(threshold n) :=
  Nat.find_spec (grows n)

theorem threshold_min {n k : ℕ} (h : 2^n ≤ 3^k) : threshold n ≤ k :=
  Nat.find_min' (grows n) h

theorem threshold_iff (n k : ℕ) : 2^n ≤ 3^k ↔ threshold n ≤ k :=
  ⟨threshold_min, fun h => (threshold_pow n).trans (Nat.pow_le_pow_right (by decide) h)⟩

theorem threshold_le (n : ℕ) : threshold n ≤ n :=
  threshold_min (Nat.pow_le_pow_left (by decide) n)

theorem threshold_low (n : ℕ) : 5*n ≤ 8*threshold n := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = (2^n)^5 := by rw [Nat.mul_comm 5, Nat.pow_mul]
    _ ≤ (3^(threshold n))^5 := Nat.pow_le_pow_left (threshold_pow n) _
    _ = (3^5)^(threshold n) := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    _ ≤ (2^8)^(threshold n) := Nat.pow_le_pow_left (by decide) _
    _ = _ := (Nat.pow_mul _ _ _).symm

theorem threshold_high (n : ℕ) : 3*threshold n ≤ 2*n+2 := by
  let k := (2*n+2)/3
  have bound : threshold n ≤ k := by
    apply threshold_min
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = 2^(2*n) := by rw [← Nat.pow_mul, Nat.mul_comm n]
      _ ≤ 2^(3*k) := Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
      _ = (2^3)^k := Nat.pow_mul _ _ _
      _ ≤ (3^2)^k := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [← Nat.pow_mul, Nat.mul_comm 2 k, Nat.pow_mul]
  dsimp [k] at bound
  omega

theorem threshold_succ (n : ℕ) :
    threshold (n+1) = threshold n ∨ threshold (n+1) = threshold n + 1 := by
  have lo : threshold n ≤ threshold (n+1) := threshold_min
    ((Nat.pow_le_pow_right (by decide) (Nat.le_succ n)).trans (threshold_pow (n+1)))
  have hi : threshold (n+1) ≤ threshold n + 1 := by
    apply threshold_min
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (threshold_pow n) (by decide)
  omega

private theorem choose_step (n : ℕ) :
    (n+1).choose (threshold (n+1)) ≤ 3*n.choose (threshold n) := by
  rcases threshold_succ n with eq | eq
  · have hc := threshold_high n
    have pos := threshold_le n
    rw [eq]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n+1-threshold n by omega)
    rw [← Nat.choose_mul_succ_eq, Nat.mul_assoc, Nat.mul_left_comm 3]
    exact Nat.mul_le_mul_left _ (by omega)
  · have hc := threshold_low (n+1)
    rw [eq] at hc ⊢
    apply Nat.le_of_mul_le_mul_right _ (show 0 < threshold n+1 by omega)
    rw [← Nat.add_one_mul_choose_eq, Nat.mul_assoc, Nat.mul_left_comm 3, Nat.mul_comm (n+1)]
    exact Nat.mul_le_mul_left _ (by omega)

/-- Passing up through d widths costs a factor of at most 3^d. -/
theorem choose_bound {m n : ℕ} (h : m ≤ n) :
    n.choose (threshold n) ≤ 3^(n-m) * m.choose (threshold m) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    apply (choose_step n).trans
    rw [show n+1-m = (n-m)+1 by omega, Nat.pow_succ', Nat.mul_assoc]
    exact Nat.mul_le_mul_left 3 ih


/-- Above the threshold, each binomial coefficient is at most 3/5
of its predecessor. This remains true beyond n, where the terms vanish. -/
private theorem ratio {n k : ℕ} (h : threshold n ≤ k) :
    5*n.choose (k+1) ≤ 3*n.choose k := by
  have low := threshold_low n
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
  rw [Nat.mul_assoc, Nat.choose_succ_right_eq, Nat.mul_assoc,
      Nat.mul_left_comm 5, Nat.mul_left_comm 3]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Telescope the finite geometric bound, retaining the remainder. -/
private theorem upper_part (n r : ℕ) :
    2*(∑ j ∈ Finset.range r, n.choose (threshold n+j)) +
      5*n.choose (threshold n+r) ≤ 5*n.choose (threshold n) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := ratio (n := n) (Nat.le_add_right (threshold n) r)
    rw [Finset.sum_range_succ, ← Nat.add_assoc (threshold n)]
    omega

/-- At most one term below the threshold survives the weaker test
2^n ≤ 3^(k+1). It is at most twice the threshold term. -/
private theorem lower_part (n : ℕ) :
    (∑ k ∈ Finset.range (threshold n), if 2^n ≤ 3^(k+1) then n.choose k else 0)
      ≤ 2*n.choose (threshold n) := by
  have hi := threshold_high n
  have le := threshold_le n
  cases e : threshold n with
  | zero => simp
  | succ k =>
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_self k))]
    · rw [if_pos ((threshold_iff n (k+1)).mpr e.le)]
      apply Nat.le_of_mul_le_mul_right _ (show 0 < n-k by omega)
      rw [← Nat.choose_succ_right_eq, Nat.mul_assoc, Nat.mul_left_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)
    · intro j hj ne
      have lt := Finset.mem_range.mp hj
      exact if_neg (fun h => by have := threshold_min h; omega)

/-- The whole numerical-order upper tail is at most a constant times
the critical level, even when one extra factor of three is allowed. -/
theorem tail_bound (n : ℕ) :
    (∑ k ∈ (Finset.range (n+1)).filter (fun k => 2^n ≤ 3^(k+1)), n.choose k)
      ≤ 5*n.choose (threshold n) := by
  let r := n+1-threshold n
  have split : n+1 = threshold n+r := by dsimp [r]; have := threshold_le n; omega
  rw [Finset.sum_filter, split, Finset.sum_range_add]
  have incl (j : ℕ) : 2^n ≤ 3^(threshold n+j+1) :=
    (threshold_iff _ _).mpr (by omega)
  simp only [if_pos (incl _)]
  have h := lower_part n
  have h' := upper_part n r
  omega


/-- Specialize the rotation count to the critical weight. -/
theorem critical_ballot (m : ℕ) (hm : 0 < m) :
    ∃ S : Finset (List Bool), m.choose (threshold m) ≤ m*S.card ∧
      ∀ w ∈ S, w.length = m ∧ w.count true = threshold m ∧
        ∀ j ≤ m, 2^j ≤ 3^((w.take j).count true) :=
  ballot m (threshold m) hm (threshold_le m) (threshold_pow m)

/-- Compare a full upper tail at width n with a family of admissible
critical words at width m. The right side loses only a polynomial factor
when the missing width is logarithmic. -/
theorem ballot_compare {m n : ℕ} (hm : 0 < m) (h : m ≤ n) :
    ∃ S : Finset (List Bool),
      (∑ k ∈ (Finset.range (n+1)).filter (fun k => 2^n ≤ 3^(k+1)), n.choose k)
        ≤ 5*3^(n-m)*m*S.card ∧
      ∀ w ∈ S, w.length = m ∧ w.count true = threshold m ∧
        ∀ j ≤ m, 2^j ≤ 3^((w.take j).count true) := by
  obtain ⟨S, count, good⟩ := critical_ballot m hm
  refine ⟨S, (tail_bound n).trans ?_, good⟩
  rw [Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_le_mul_left 5 ((choose_bound h).trans (Nat.mul_le_mul_left _ count))

end SmallMachineRank.Entropy
