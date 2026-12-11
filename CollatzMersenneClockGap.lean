import CollatzMersenneRigidity

namespace CollatzMersenneClockGap

open CollatzDescent CollatzMersenneRigidity

/-- The leading term of the shifted iterate at common denominator `2^h`. -/
def crestLeading (r t h : Nat) : Nat :=
  2^(h-t) * 3^(r + oddCount (3^r-1) t)

/-- Absolute difference in natural arithmetic. -/
def absGap (a b : Nat) : Nat := (a-b) + (b-a)

private theorem crest_affine (r t h : Nat) (ht : t ≤ h) :
    ∃ c, 2^h * (iterate (3^r-1) t + 1) = crestLeading r t h + c ∧ c < 3^h := by
  obtain ⟨c, hc, bound⟩ := normalized_affine_tight (3^r-1) t h ht
  have crest : (3:Nat)^r - 1 + 1 = 3^r :=
    Nat.sub_add_cancel (Nat.pow_pos (by decide))
  rw [crest, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (oddCount (3^r-1) t) r] at hc
  exact ⟨c, hc, bound⟩

/-- A collision forces the difference of the leading terms below the
common offset bound. -/
theorem leading_gap_lt_of_collision (r m i j h : Nat) (hi : i ≤ h) (hj : j ≤ h)
    (collision : iterate (3^r-1) i = iterate (3^m-1) j) :
    absGap (crestLeading r i h) (crestLeading m j h) < 3^h := by
  obtain ⟨c, hc, cSmall⟩ := crest_affine r i h hi
  obtain ⟨d, hd, dSmall⟩ := crest_affine m j h hj
  have total := hc.symm.trans (by rw [collision, hd])
  unfold absGap
  omega

/-- A lower bound on the separation of distinct leading terms rules them
out at a collision. The external bound can use any common comparison scale. -/
theorem collision_rigidity_of_gap_at_scale (r m i j h D scale : Nat)
    (hi : i ≤ h) (hj : j ≤ h) (positive : 0 < D) (large : D * 3^h ≤ scale)
    (separated : crestLeading r i h ≠ crestLeading m j h →
      scale ≤ D * absGap (crestLeading r i h) (crestLeading m j h))
    (collision : iterate (3^r-1) i = iterate (3^m-1) j) :
    i = j ∧ r + oddCount (3^r-1) i = m + oddCount (3^m-1) j := by
  have leadingEq : crestLeading r i h = crestLeading m j h := by
    by_cases same : crestLeading r i h = crestLeading m j h
    · exact same
    · have strict := Nat.mul_lt_mul_of_pos_left
        (leading_gap_lt_of_collision r m i j h hi hj collision) positive
      have lower := Nat.le_trans large (separated same)
      omega
  obtain ⟨time, counts, _⟩ := scale_offset_unique 3 0 (h-i) (h-j)
    (r + oddCount (3^r-1) i) (m + oddCount (3^m-1) j) 0 0 (by decide) (by decide)
    (Nat.zero_le _) (Nat.zero_le _) (by decide) (by decide) (by
      simpa [crestLeading] using leadingEq)
  exact ⟨by omega, counts⟩

/-- It suffices to separate distinct leading terms relative to the larger
starting exponent's leading term. -/
theorem collision_rigidity_of_relative_gap (r m i j h D : Nat)
    (hi : i ≤ h) (hj : j ≤ h) (positive : 0 < D) (large : D * 3^h ≤ 3^r)
    (separated : crestLeading r i h ≠ crestLeading m j h →
      crestLeading r i h ≤ D * absGap (crestLeading r i h) (crestLeading m j h))
    (collision : iterate (3^r-1) i = iterate (3^m-1) j) :
    i = j ∧ r + oddCount (3^r-1) i = m + oddCount (3^m-1) j := by
  have crestLower : 3^r ≤ crestLeading r i h := by
    unfold crestLeading
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  exact collision_rigidity_of_gap_at_scale r m i j h D _ hi hj positive
    (Nat.le_trans large crestLower) separated collision

/-- Check relative separation only where residual powers of two and three
compete and both exponents are at most `h`. -/
def FinitePowerGap (h D : Nat) : Prop :=
  ∀ a : Fin (h+1), ∀ b : Fin (h+1),
    (2:Nat)^a.val ≠ 3^b.val → max (2^a.val) (3^b.val) ≤ D * absGap (2^a.val) (3^b.val)

private theorem gap_comm (x y : Nat) : absGap x y = absGap y x := by
  simp [absGap, Nat.add_comm]

private theorem gap_scale (k x y : Nat) : absGap (k*x) (k*y) = k*absGap x y := by
  simp only [absGap, Nat.mul_add, Nat.mul_sub]

private theorem scaled_separation (k x y D : Nat)
    (separated : max x y ≤ D * absGap x y) :
    max (k*x) (k*y) ≤ D * absGap (k*x) (k*y) := by
  have scaleMax : max (k*x) (k*y) ≤ k * max x y := Nat.max_le.mpr
    ⟨Nat.mul_le_mul_left _ (Nat.le_max_left _ _),
     Nat.mul_le_mul_left _ (Nat.le_max_right _ _)⟩
  calc
    _ ≤ _ := scaleMax
    _ ≤ k * (D * absGap x y) := Nat.mul_le_mul_left _ separated
    _ = _ := by rw [gap_scale]; ac_rfl

private theorem separated_of_double (x y D : Nat) (double : 2*x ≤ y) (large : 2 ≤ D) :
    max x y ≤ D * absGap x y := by
  have xy : x ≤ y := by omega
  rw [Nat.max_eq_right xy, absGap, Nat.sub_eq_zero_of_le xy, Nat.zero_add]
  exact Nat.le_trans (by omega : y ≤ 2*(y-x)) (Nat.mul_le_mul_right _ large)

private theorem powers_split (a b c d : Nat) (ha : a ≤ c) (hb : b ≤ d) :
    2^c * 3^d = (2^a * 3^b) * (2^(c-a) * 3^(d-b)) := by
  calc
    _ = (2^a * 2^(c-a)) * (3^b * 3^(d-b)) := by
      rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_sub_of_le ha, Nat.add_sub_of_le hb]
    _ = _ := by ac_rfl

private theorem monomial_separation_ordered (h D a b c d : Nat)
    (ha : a ≤ c) (hc : c ≤ h) (large : 2 ≤ D) (tested : FinitePowerGap h D)
    (distinct : 2^a * 3^b ≠ 2^c * 3^d) :
    max (2^a * 3^b) (2^c * 3^d) ≤ D * absGap (2^a * 3^b) (2^c * 3^d) := by
  by_cases hb : b ≤ d
  · rw [powers_split a b c d ha hb] at distinct ⊢
    let k := 2^a * 3^b
    let z := 2^(c-a) * 3^(d-b)
    have zPos : 0 < z := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have zNe : z ≠ 1 := by
      intro eq
      exact distinct (by change k = k*z; rw [eq, Nat.mul_one])
    have gap : max 1 z ≤ D * absGap 1 z := separated_of_double 1 z D (by omega) large
    simpa only [Nat.mul_one] using scaled_separation k 1 z D gap
  · have db : d ≤ b := by omega
    have fLeft : 2^a * 3^b = (2^a * 3^d) * 3^(b-d) := by
      simpa using powers_split a d a b (Nat.le_refl a) db
    have fRight : 2^c * 3^d = (2^a * 3^d) * 2^(c-a) := by
      simpa using powers_split a d c d ha (Nat.le_refl d)
    rw [fLeft, fRight] at distinct ⊢
    have residual : 3^(b-d) ≠ 2^(c-a) := fun eq => distinct (by rw [eq])
    apply scaled_separation
    by_cases bound : b-d ≤ h
    · rw [gap_comm, Nat.max_comm]
      exact tested ⟨c-a, by omega⟩ ⟨b-d, by omega⟩ (Ne.symm residual)
    · rw [gap_comm, Nat.max_comm]
      apply separated_of_double _ _ _ _ large
      rw [Nat.mul_comm 2, ← Nat.pow_succ]
      exact Nat.le_trans (Nat.pow_le_pow_left (by decide) _)
        (Nat.pow_le_pow_right (by decide) (by omega))

/-- Factoring out the common monomial leaves either an automatic factor-two
separation or a comparison between the two small pure powers in the test. -/
theorem monomial_separation_of_finite_power_gap (h D a b c d : Nat)
    (ha : a ≤ h) (hc : c ≤ h) (large : 2 ≤ D) (tested : FinitePowerGap h D)
    (distinct : 2^a * 3^b ≠ 2^c * 3^d) :
    max (2^a * 3^b) (2^c * 3^d) ≤ D * absGap (2^a * 3^b) (2^c * 3^d) := by
  by_cases order : a ≤ c
  · exact monomial_separation_ordered h D a b c d order hc large tested distinct
  · rw [gap_comm, Nat.max_comm]
    exact monomial_separation_ordered h D c d a b (by omega) ha large tested (Ne.symm distinct)

/-- A finite arithmetic test depending only on `h` and `D` gives equal
clocks and total odd counts for any crest collision satisfying the scale
bound. No lower bound on the other exponent is required. -/
theorem collision_rigidity_of_finite_power_gap (r m i j h D : Nat)
    (hi : i ≤ h) (hj : j ≤ h) (large : D * 3^h ≤ 3^r)
    (dLarge : 2 ≤ D) (tested : FinitePowerGap h D)
    (collision : iterate (3^r-1) i = iterate (3^m-1) j) :
    i = j ∧ r + oddCount (3^r-1) i = m + oddCount (3^m-1) j := by
  apply collision_rigidity_of_relative_gap r m i j h D hi hj (by omega) large _ collision
  intro distinct
  exact Nat.le_trans (Nat.le_max_left _ _) <|
    monomial_separation_of_finite_power_gap h D (h-i) _ (h-j) _
      (Nat.sub_le _ _) (Nat.sub_le _ _) dLarge tested distinct

/-- The same finite test applies if the meeting is at least the original
start and that height pays for both the offset and the separation bound. -/
theorem collision_rigidity_above_mersenne_start (r m i j h D : Nat)
    (hi : i ≤ h) (hj : j ≤ h) (large : (D+1)*3^h ≤ 2^(h+r))
    (high : 2^r ≤ iterate (3^r-1) i + 1) (dLarge : 2 ≤ D)
    (tested : FinitePowerGap h D)
    (collision : iterate (3^r-1) i = iterate (3^m-1) j) :
    i = j ∧ r + oddCount (3^r-1) i = m + oddCount (3^m-1) j := by
  obtain ⟨c, hc, small⟩ := crest_affine r i h hi
  have highScaled : 2^(h+r) ≤ 2^h * (iterate (3^r-1) i + 1) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ high
  have scale := Nat.le_trans large highScaled
  rw [hc, Nat.add_mul, Nat.one_mul] at scale
  apply collision_rigidity_of_gap_at_scale r m i j h D (crestLeading r i h)
    hi hj (by omega) (by omega) _ collision
  intro distinct
  exact Nat.le_trans (Nat.le_max_left _ _) <|
    monomial_separation_of_finite_power_gap h D (h-i) _ (h-j) _
      (Nat.sub_le _ _) (Nat.sub_le _ _) dLarge tested distinct

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The finite arithmetic test through 64 holds with separation factor 75. -/
theorem finite_power_gap_64 : FinitePowerGap 64 75 := by
  unfold FinitePowerGap absGap
  decide

/-- For suffix budgets through 64, four additional powers of three suffice. -/
theorem collision_rigidity_within_64 (r m i j h : Nat)
    (hi : i ≤ h) (hj : j ≤ h) (horizon : h ≤ 64) (large : h+4 ≤ r)
    (collision : iterate (3^r-1) i = iterate (3^m-1) j) :
    i = j ∧ r + oddCount (3^r-1) i = m + oddCount (3^m-1) j := by
  have scale : 75*3^h ≤ 3^r := calc
    _ ≤ 3^4*3^h := Nat.mul_le_mul_right _ (by decide)
    _ = 3^(h+4) := by rw [Nat.pow_add, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) large
  have checked : FinitePowerGap h 75 := by
    intro a b distinct
    have ha := a.isLt
    have hb := b.isLt
    exact finite_power_gap_64 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ distinct
  exact collision_rigidity_of_finite_power_gap r m i j h 75 hi hj scale (by decide)
    checked collision

end CollatzMersenneClockGap
