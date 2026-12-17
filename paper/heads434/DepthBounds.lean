import DepthFamily
import DepthUpper

/-!
# Quantitative bounds on the greatest coverable depth

All three budget conventions refer to precisely the same two-tape model.
The upper bound is independent of family size. The two-rank lower bound
charges 3m+4 states per reader. The second construction uses two readers
per prime, plus a shared pair for comparisons within a single width.
-/

namespace SmallMachineRank.Depth

/-- A per-reader bound with at most two members. -/
theorem pair_lower {m Q : ℕ} (hm : 0 < m) (room : 3*m+4 ≤ Q) :
    m-1 ≤ depth (pair Q) := by
  have b : BddAbove {r | Can (pair Q) r} := by
    apply (bounded Q).mono
    rintro r ⟨rs,h,c⟩
    exact ⟨rs,h.2,c⟩
  exact le_csSup b ⟨ranks m hm, ⟨by simp [ranks],
    fun R mem => (ranks_per hm le_rfl R mem).trans room⟩,two_cover hm⟩

/-- The same two readers, charged together. -/
theorem two_total {m Q : ℕ} (hm : 0 < m) (room : 6*m+8 ≤ Q) :
    ∃ rs : List Rank, rs.length = 2 ∧ total Q rs ∧ Covers rs (m-1) :=
  ⟨ranks m hm,by simp [ranks],by rwa [total,ranks_cost],two_cover hm⟩

theorem per_lower {M Q : ℕ} (hm : 0 < M) (room : 3*M ≤ Q) :
    Nat.lcmUpto M - 1 ≤ depth (per Q) :=
  le_csSup (bounded Q) ⟨family M, fun R mem => (family_per M hm R mem).trans room,
    family_covers M⟩

theorem total_lower {M Q : ℕ} (room : 6+6*(powers M).sum ≤ Q) :
    Nat.lcmUpto M - 1 ≤ depth (total Q) := by
  have b : BddAbove {r | Can (total Q) r} := by
    apply (bounded Q).mono
    rintro r ⟨rs,h,c⟩
    exact ⟨rs,total_per h,c⟩
  exact le_csSup b ⟨family M,by rwa [total,family_cost],family_covers M⟩

/-- One finite inequality for both endpoints of the per-reader range. -/
theorem per_bounds (M : ℕ) (hm : 0 < M) :
    2^M ≤ (M+1)*(depth (per (3*M))+1) ∧
    depth (per (3*M)) < upper (3*M) := by
  have lo := per_lower hm le_rfl
  exact ⟨(Chebyshev.two_pow_le_mul_lcmUpto M).trans
    (Nat.mul_le_mul_left _ (by omega)), depth_per_upper _⟩

/-- The total budget can be expressed using just the prime count. -/
theorem total_bounds (M : ℕ) :
    let Q := 6+6*M*Nat.primeCounting M
    2^M ≤ (M+1)*(depth (total Q)+1) ∧ depth (total Q) < upper Q := by
  have room := family_total M
  rw [total,family_cost] at room
  have lo := total_lower room
  exact ⟨(Chebyshev.two_pow_le_mul_lcmUpto M).trans
    (Nat.mul_le_mul_left _ (by omega)), (depth_total_le _).trans_lt (depth_per_upper _)⟩

open Filter

/-- In particular the construction needs only O(M² / log M) states
in total. Chebyshev's prime-counting estimate is in Mathlib. -/
theorem eventual_cost {ε : ℝ} (eps : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, (cost (family M) : ℝ) ≤
      6 + 6 * M * ((Real.log 4 + ε) * M / Real.log M) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le eps)] with M h
  rw [Nat.floor_natCast] at h
  have c := family_total M
  unfold total at c
  have bound := Nat.cast_le (α := ℝ) |>.mpr c
  push_cast at bound
  exact bound.trans (by gcongr)

/-- The elementary upper bound needs no estimate on logarithms. -/
theorem elementary_upper (Q : ℕ) :
    depth (per Q) < 2^(27*Nat.lcmUpto Q*2^(2*Q^2+1)) :=
  (depth_per_upper Q).trans_le (limit_le_pow (common Q) _ (Nat.succ_pos _))

end SmallMachineRank.Depth
