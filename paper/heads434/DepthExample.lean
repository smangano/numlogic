import DepthBounds

/-!
# Concrete budgets for the prime power family

The kernel checks the product of the moduli for the first missed
depth and their sum for the total cost. Both bounds use the same
family of readers.
-/

namespace SmallMachineRank.Depth

private theorem concrete (M : ℕ) (hm : 0 < M) {r Q : ℕ}
    (h : Nat.lcmUpto M - 1 = r ∧ 6 + 6*(powers M).sum = Q) :
    r ≤ depth (per (3*M)) ∧ r ≤ depth (total Q) := by
  rw [← h.1]
  exact ⟨per_lower hm le_rfl, total_lower h.2.le⟩

/-- The eight moduli 16, 9, 5, 7, 11, 13, 17 and 19 sum to 97. -/
theorem depth_19 :
    232792559 ≤ depth (per 57) ∧ 232792559 ≤ depth (total 588) := by
  apply concrete 19 (by decide)
  rw [Nat.lcmUpto_eq_prod_pow_log, powers, Finset.sum_map_toList]
  decide +kernel

/-- The fifteen moduli through 49 sum to 444. The largest is 7². -/
theorem depth_49 :
    3099044504245996706399 ≤ depth (per 147) ∧
    3099044504245996706399 ≤ depth (total 2670) := by
  apply concrete 49 (by decide)
  rw [Nat.lcmUpto_eq_prod_pow_log, powers, Finset.sum_map_toList]
  decide +kernel

end SmallMachineRank.Depth
