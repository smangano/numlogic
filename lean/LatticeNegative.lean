import LatticePeriodBase

/-!
# A small signed box for four fixed periods

Apply Kucinski's coordinate product estimate (Theorem 1 and Corollary 2)
to the most negative coordinate of the shared-branch map. The fixed length
gives a discrete lower bound on the active count. To avoid logarithms,
multiply out the inequality with the factor 29/10.
-/

namespace Lattice2465

variable {n : Nat}

/-- A lower bound on the active count yields both strict inequalities.
The integer q is one less than the first possible active count. -/
private theorem threshold {p a : Nat} (q : Nat)
    (lo : (3 : Int)^q < 2^p)
    (hi : (2 : Int)^p < 3^(q+1) ∧ 2^p * (10 : Int)^(q+1) < 29^(q+1))
    (large : (2 : Int)^p ≤ 3^a) :
    (2 : Int)^p < 3^a ∧ 2^p * (10 : Int)^a < 29^a := by
  have lower : q+1 ≤ a := by
    apply Nat.le_of_not_gt
    intro small
    rcases Nat.eq_or_lt_of_le (show a ≤ q by omega) with eq | lt
    · subst a
      omega
    · have := Int.pow_lt_pow_of_lt (by decide : (1 : Int) < 3) lt
      omega
  obtain ⟨k, rfl⟩ := Nat.le.dest lower
  clear large lower
  induction k with
  | zero => exact hi
  | succ k ih =>
    rw [← Nat.add_assoc, Int.pow_succ, Int.pow_succ, Int.pow_succ, ← Int.mul_assoc]
    have := Int.pow_pos (m := q+1+k) (by decide : (0 : Int) < 29)
    have := Int.pow_pos (m := q+1+k) (by decide : (0 : Int) < 3)
    omega

private theorem listedThreshold {p a : Nat} (listed : Listed p)
    (large : (2 : Int)^p ≤ 3^a) :
    (2 : Int)^p < 3^a ∧ 2^p * (10 : Int)^a < 29^a := by
  rcases listed with rfl | rfl | rfl | rfl
  · exact threshold 1 (by decide) (by decide) large
  · exact threshold 3 (by decide) (by decide) large
  · exact threshold 5 (by decide) (by decide) large
  · exact threshold 29 (by decide) (by decide) large

/-- If an entry remains at most −10, each A multiplies its magnitude
by at least 29/10 before halving. -/
private theorem productBound (z : Fin n → Int) (j : Fin n) (t : Nat)
    (low : ∀ s, s < t → orbit z s j ≤ -10) :
    (2 : Int)^t * 10^(activeCount z t) * orbit z t j ≤ 29^(activeCount z t) * z j := by
  induction t with
  | zero => simp [activeCount, orbit]
  | succ t ih =>
    have prev := ih (fun s hs => low s (by omega))
    have atTick := low t (Nat.lt_succ_self t)
    have nn : 0 ≤ (2 : Int)^t * 10^(activeCount z t) :=
      Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.pow_nonneg (by decide))
    rw [activeCount, activeAt, orbit, C, Int.pow_succ 2]
    cases h : allEven (orbit z t) with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have even := (decide_eq_true_iff.mp h) j
      have eq : 2 * (orbit z t j / 2) = orbit z t j := by omega
      rw [← eq] at prev
      exact Int.le_trans (Int.le_of_eq (by ac_rfl)) prev
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      have factor : 2 * 10 * ((3 * orbit z t j + orbit z t j % 2) / 2)
          ≤ 29 * orbit z t j := by omega
      rw [Int.pow_succ 10, Int.pow_succ 29]
      calc
        _ = 2^t * 10^(activeCount z t) *
            (2 * 10 * ((3 * orbit z t j + orbit z t j % 2) / 2)) := by ac_rfl
        _ ≤ 2^t * 10^(activeCount z t) * (29 * orbit z t j) :=
          Int.mul_le_mul_of_nonneg_left factor nn
        _ = 29 * (2^t * 10^(activeCount z t) * orbit z t j) := by ac_rfl
        _ ≤ 29 * (29^(activeCount z t) * z j) :=
          Int.mul_le_mul_of_nonneg_left prev (by decide)
        _ = _ := by ac_rfl

/-- A return at a listed length with any negative coordinate has a phase
entirely in [−9, 0], independent of dimension and multiplicity. -/
theorem smallNegative (z : Fin n → Int) (p : Nat) (listed : Listed p)
    (closed : orbit z p = z) (neg : ∃ i, z i < 0) :
    ∃ s : Nat, ∀ i, -9 ≤ orbit z s i ∧ orbit z s i ≤ 0 := by
  obtain ⟨k, hk⟩ := neg
  have around (i : Fin n) : (3 : Int)^(activeCount z p) * z i ≤ 2^p * z i := by
    simpa only [closed] using affine_lower z i p
  have large : (2 : Int)^p ≤ 3^(activeCount z p) := by
    apply Int.le_of_not_gt
    intro h
    exact Int.not_lt.mpr (around k) (Int.mul_lt_mul_of_neg_right h hk)
  obtain ⟨expands, strict⟩ := listedThreshold listed large
  have nonpos (t : Nat) (i : Fin n) : orbit z t i ≤ 0 := by
    induction t with
    | zero =>
      rw [orbit]
      apply Int.le_of_not_gt
      intro hi
      exact Int.not_lt.mpr (around i) (Int.mul_lt_mul_of_pos_right expands hi)
    | succ t ih =>
      rw [orbit, C]
      split <;> dsimp only <;> omega
  -- Both branches are increasing, so one index always attains the minimum.
  have hmem : z k ∈ List.ofFn z := List.mem_ofFn.mpr ⟨k, rfl⟩
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp (List.min_mem (List.ne_nil_of_mem hmem))
  have least (t : Nat) (i : Fin n) : orbit z t j ≤ orbit z t i := by
    induction t with
    | zero =>
      rw [orbit, hj]
      exact List.min_le_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)
    | succ t ih =>
      rw [orbit, C]
      split <;> dsimp only <;> omega
  have phase : ∃ s, -9 ≤ orbit z s j := by
    apply Classical.byContradiction
    intro no
    have low (s : Nat) : orbit z s j ≤ -10 := by
      have := (not_exists.mp no) s
      omega
    have bound := productBound z j p (fun s _ => low s)
    rw [closed] at bound
    have hjneg : z j < 0 := Int.lt_of_le_of_lt (least 0 k) hk
    exact Int.not_lt.mpr bound (Int.mul_lt_mul_of_neg_right strict hjneg)
  obtain ⟨s, hs⟩ := phase
  exact ⟨s, fun i => ⟨Int.le_trans hs (least s i), nonpos s i⟩⟩

end Lattice2465
