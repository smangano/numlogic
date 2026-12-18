import LatticePeriodBase

/-!
# A signed box from any fixed period

Apply Kucinski's coordinate product estimate (Theorem 1 and Corollary 2)
to the most negative coordinate of the shared-branch map. The fixed length
gives a discrete lower bound on the active count. To avoid logarithms,
multiply out the inequality with the factor (3d−1)/d, where d is the
first magnitude to be excluded.
-/

namespace Lattice2465

variable {n : Nat}

/-- The lap multiplier cannot be contracting at a negative coordinate. -/
theorem negativeActiveLower {z : Fin n → Int} {p q : Nat}
    (lo : (3 : Int)^q < 2^p) (closed : orbit z p = z) (neg : ∃ i, z i < 0) :
    q+1 ≤ activeCount z p := by
  obtain ⟨k, hk⟩ := neg
  have bound := affine_lower z k p
  rw [closed] at bound
  have large : (2 : Int)^p ≤ 3^(activeCount z p) :=
    Int.le_of_not_gt (fun h => Int.not_lt.mpr bound (Int.mul_lt_mul_of_neg_right h hk))
  apply Nat.le_of_not_gt
  intro small
  rcases Nat.eq_or_lt_of_le (show activeCount z p ≤ q by omega) with eq | lt
  · rw [eq] at large
    omega
  · have := Int.pow_lt_pow_of_lt (by decide : (1 : Int) < 3) lt
    omega

/-- Once both inequalities hold they persist at all larger counts. -/
private theorem threshold {p a : Nat} (q : Nat) {d : Int} (hd : 0 < d)
    (hi : (2 : Int)^p < 3^(q+1) ∧ 2^p * d^(q+1) < (3*d-1)^(q+1))
    (lower : q+1 ≤ a) :
    (2 : Int)^p < 3^a ∧ 2^p * d^a < (3*d-1)^a := by
  obtain ⟨k, rfl⟩ := Nat.le.dest lower
  clear lower
  induction k with
  | zero => exact hi
  | succ k ih =>
    rw [← Nat.add_assoc, Int.pow_succ, Int.pow_succ, Int.pow_succ, ← Int.mul_assoc]
    constructor
    · have := Int.pow_pos (m := q+1+k) (by decide : (0 : Int) < 3)
      omega
    · exact Int.lt_of_lt_of_le (Int.mul_lt_mul_of_pos_right ih.2 hd)
        (Int.mul_le_mul_of_nonneg_left (by omega) (Int.pow_nonneg (by omega)))

private theorem activeFactor {x d : Int} (hd : 0 < d) (hx : x ≤ -d) :
    2 * d * ((3*x + x%2) / 2) ≤ (3*d-1) * x := by
  calc
    _ = d * (2 * ((3*x + x%2) / 2)) := by ac_rfl
    _ ≤ d * (3*x + 1) := Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hd)
    _ = 3*d*x + d := by rw [Int.mul_add, Int.mul_one]; ac_rfl
    _ ≤ (3*d-1) * x := by rw [Int.sub_mul, Int.one_mul]; omega

/-- If an entry remains at most −d, each A multiplies its magnitude
by at least (3d−1)/d before halving. -/
private theorem productBound (z : Fin n → Int) (j : Fin n) (t : Nat)
    {d : Int} (hd : 0 < d) (low : ∀ s, s < t → orbit z s j ≤ -d) :
    (2 : Int)^t * d^(activeCount z t) * orbit z t j ≤ (3*d-1)^(activeCount z t) * z j := by
  induction t with
  | zero => simp [activeCount, orbit]
  | succ t ih =>
    have prev := ih (fun s hs => low s (by omega))
    have atTick := low t (Nat.lt_succ_self t)
    have nn : 0 ≤ (2 : Int)^t * d^(activeCount z t) :=
      Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.pow_nonneg (Int.le_of_lt hd))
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
      rw [Int.pow_succ d, Int.pow_succ (3*d-1)]
      calc
        _ = 2^t * d^(activeCount z t) *
            (2 * d * ((3 * orbit z t j + orbit z t j % 2) / 2)) := by ac_rfl
        _ ≤ 2^t * d^(activeCount z t) * ((3*d-1) * orbit z t j) :=
          Int.mul_le_mul_of_nonneg_left (activeFactor hd atTick) nn
        _ = (3*d-1) * (2^t * d^(activeCount z t) * orbit z t j) := by ac_rfl
        _ ≤ (3*d-1) * ((3*d-1)^(activeCount z t) * z j) :=
          Int.mul_le_mul_of_nonneg_left prev (by omega)
        _ = _ := by ac_rfl

/-- A lower bound on the active count, possibly stronger than the one
forced by the sign, bounds all coordinates at a common phase. -/
theorem smallNegativeOfActive (z : Fin n → Int) {p : Nat} (q : Nat)
    (d : Int) (hd : 0 < d) (lower : q+1 ≤ activeCount z p)
    (hi : (2 : Int)^p < 3^(q+1) ∧ 2^p * d^(q+1) < (3*d-1)^(q+1))
    (closed : orbit z p = z) (neg : ∃ i, z i < 0) :
    ∃ s : Nat, ∀ i, 1-d ≤ orbit z s i ∧ orbit z s i ≤ 0 := by
  obtain ⟨k, hk⟩ := neg
  have around (i : Fin n) : (3 : Int)^(activeCount z p) * z i ≤ 2^p * z i := by
    simpa only [closed] using affine_lower z i p
  obtain ⟨expands, strict⟩ := threshold q hd hi lower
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
  have phase : ∃ s, 1-d ≤ orbit z s j := by
    apply Classical.byContradiction
    intro no
    have low (s : Nat) : orbit z s j ≤ -d := by
      have := (not_exists.mp no) s
      omega
    have bound := productBound z j p hd (fun s _ => low s)
    rw [closed] at bound
    have hjneg : z j < 0 := Int.lt_of_le_of_lt (least 0 k) hk
    exact Int.not_lt.mpr bound (Int.mul_lt_mul_of_neg_right strict hjneg)
  obtain ⟨s, hs⟩ := phase
  exact ⟨s, fun i => ⟨Int.le_trans hs (least s i), nonpos s i⟩⟩

/-- For any period p, an integer certificate bounds all coordinates
at the same phase of a signed return containing a negative entry.
The first possible active count is q+1. -/
theorem smallNegativeOfBound (z : Fin n → Int) {p : Nat} (q : Nat)
    (d : Int) (hd : 0 < d) (lo : (3 : Int)^q < 2^p)
    (hi : (2 : Int)^p < 3^(q+1) ∧ 2^p * d^(q+1) < (3*d-1)^(q+1))
    (closed : orbit z p = z) (neg : ∃ i, z i < 0) :
    ∃ s : Nat, ∀ i, 1-d ≤ orbit z s i ∧ orbit z s i ≤ 0 :=
  smallNegativeOfActive z q d hd (negativeActiveLower lo closed neg) hi closed neg

/-- A return at a listed length with any negative coordinate has a phase
entirely in [−9, 0], independent of dimension and multiplicity. -/
theorem smallNegative (z : Fin n → Int) (p : Nat) (listed : Listed p)
    (closed : orbit z p = z) (neg : ∃ i, z i < 0) :
    ∃ s : Nat, ∀ i, -9 ≤ orbit z s i ∧ orbit z s i ≤ 0 := by
  rcases listed with rfl | rfl | rfl | rfl
  · exact smallNegativeOfBound z 1 10 (by decide) (by decide) (by decide) closed neg
  · exact smallNegativeOfBound z 3 10 (by decide) (by decide) (by decide) closed neg
  · exact smallNegativeOfBound z 5 10 (by decide) (by decide) (by decide) closed neg
  · exact smallNegativeOfBound z 29 10 (by decide) (by decide) (by decide) closed neg

/-- Magnitude bound for negative entries at the three additional periods. -/
def extraLimit (p : Nat) : Nat := if p = 3 then 5 else if p = 11 then 35 else 295

theorem smallNegativeTight {p : Nat} (z : Fin n → Int) (hp : p = 3 ∨ p = 11 ∨ p = 19)
    (closed : orbit z p = z) (neg : ∃ i, z i < 0) :
    ∃ s : Nat, ∀ i, -(extraLimit p : Int) ≤ orbit z s i ∧ orbit z s i ≤ 0 := by
  rcases hp with rfl | rfl | rfl
  · exact smallNegativeOfBound z 1 6 (by decide) (by decide) (by decide) closed neg
  · exact smallNegativeOfBound z 6 36 (by decide) (by decide) (by decide) closed neg
  · exact smallNegativeOfBound z 11 296 (by decide) (by decide) (by decide) closed neg

theorem smallNegativeExtra {p : Nat} (z : Fin n → Int) (hp : p = 3 ∨ p = 11 ∨ p = 19)
    (closed : orbit z p = z) (neg : ∃ i, z i < 0) :
    ∃ s : Nat, ∀ i, -295 ≤ orbit z s i ∧ orbit z s i ≤ 0 := by
  obtain ⟨s, hs⟩ := smallNegativeTight z hp closed neg
  have bound : extraLimit p ≤ 295 := by rcases hp with rfl | rfl | rfl <;> decide
  exact ⟨s, fun i => ⟨by have := (hs i).1; omega, (hs i).2⟩⟩

end Lattice2465
