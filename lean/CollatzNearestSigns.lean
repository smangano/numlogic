import CollatzNearestInteger

/-! Exact interval comparisons for shadowing powers of 9/8. If an integer
`k i` is within 1/9 of η(9/8)^i, comparison of the two errors at i and
i+n gives `Shadow`. This file only needs that integer inequality. -/

namespace CollatzNearestSigns

def defect (k : Nat → Int) (i : Nat) : Int := 8 * k (i+1) - 9 * k i

def displacement (k : Nat → Int) (i n : Nat) : Int :=
  (8^n : Nat) * k (i+n) - (9^n : Nat) * k i

def Shadow (k : Nat → Int) : Prop :=
  ∀ i n, 9 * (displacement k i n).natAbs ≤ 8^n + 9^n

theorem defect_range {k : Nat → Int} (bound : Shadow k) (i : Nat) :
    defect k i = -1 ∨ defect k i = 0 ∨ defect k i = 1 := by
  have lim : 9 * (defect k i).natAbs ≤ 17 := bound i 1
  omega

private theorem first_step (k : Nat → Int) (i n : Nat) :
    displacement k i (n+1) =
      (9^n : Nat) * defect k i + 8 * displacement k (i+1) n := by
  simp only [displacement, defect, Nat.pow_succ, Int.natCast_mul,
    show i+(n+1) = i+1+n by omega]
  grind only

private theorem last_after_zeros (k : Nat → Int) (i n : Nat)
    (zeros : ∀ s < n, defect k (i+s) = 0) :
    displacement k i (n+1) = (8^n : Nat) * defect k (i+n) := by
  induction n generalizing i with
  | zero => simp [displacement, defect]
  | succ n ih =>
    have tail (s : Nat) (hs : s < n) : defect k (i+1+s) = 0 := by
      rw [show i+1+s = i+(s+1) by omega]
      exact zeros (s+1) (by omega)
    rw [first_step, show defect k i = 0 by simpa using zeros 0 (by omega), ih (i+1) tail]
    simp only [Int.mul_zero, Int.zero_add, Nat.pow_succ', Int.natCast_mul,
      show i+1+n = i+(n+1) by omega]
    grind only

/-- The two endpoints of a string of zero defects cannot both have the
same nonzero sign. The closed error bound 1/9 suffices. -/
theorem no_equal_endpoints {k : Nat → Int} (bound : Shadow k) (i n : Nat)
    (nonzero : defect k i ≠ 0) (zeros : ∀ s < n, defect k (i+1+s) = 0) :
    defect k i ≠ defect k (i+1+n) := by
  intro same
  have span := first_step k i (n+1)
  rw [last_after_zeros k (i+1) n zeros, ← same] at span
  have clear : displacement k i (n+2) =
      ((9^(n+1)+8^(n+1) : Nat) : Int) * defect k i := by
    rw [span, Int.natCast_add, Nat.pow_succ' (m := 8), Int.natCast_mul]
    grind only
  have unit : (defect k i).natAbs = 1 := by
    rcases defect_range bound i with h | h | h
    · rw [h]; decide
    · exact (nonzero h).elim
    · rw [h]; decide
  have lim := bound i (n+2)
  rw [clear, Int.natAbs_mul, Int.natAbs_natCast, unit, Nat.mul_one,
    Nat.pow_succ 9 (n+1), Nat.pow_succ 8 (n+1)] at lim
  have := Nat.pow_pos (by decide : 0 < 8) (n := n+1)
  omega

/-- If any rounded state is nonzero, every subsequent state is nonzero.
This gives cofinally many nonzero states even when k 0 = 0. -/
theorem state_cofinal {k : Nat → Int} (bound : Shadow k) (nz : ∃ t, k t ≠ 0) :
    ∀ i, ∃ j, i ≤ j ∧ k j ≠ 0 := by
  obtain ⟨t, ht⟩ := nz
  intro i
  refine ⟨t+i, by omega, ?_⟩
  intro vanishes
  have lim := bound t i
  simp only [displacement, vanishes, Int.mul_zero, Int.zero_sub, Int.natAbs_neg,
    Int.natAbs_mul, Int.natAbs_natCast] at lim
  have pos : 0 < (k t).natAbs := Int.natAbs_pos.mpr ht
  have lower := Nat.le_mul_of_pos_right (9^i) pos
  have upper := Nat.pow_le_pow_left (by decide : 8 ≤ 9) i
  have hp := Nat.pow_pos (by decide : 0 < 9) (n := i)
  omega

private theorem least_hit (p : Nat → Prop) (has : ∃ j, p j) :
    ∃ j, p j ∧ ∀ s < j, ¬ p s := by
  obtain ⟨j, hj⟩ := has
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases smaller : ∃ s, s < j ∧ p s
    · obtain ⟨s, lt, good⟩ := smaller
      exact ih s lt good
    · exact ⟨j, hj, fun s h hs => smaller ⟨s, h, hs⟩⟩

/-- At time i the sign is the next nonzero defect. Across a zero it
stays fixed, and across a nonzero defect it flips. -/
theorem signs_of_shadow {k : Nat → Int} (bound : Shadow k)
    (often : ∀ i, ∃ j, i ≤ j ∧ defect k j ≠ 0) :
    ∃ s : Nat → Int, (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ i, 2 * defect k i = s i - s (i+1) := by
  classical
  have hits (i : Nat) := least_hit (fun j => i ≤ j ∧ defect k j ≠ 0) (often i)
  let first := fun i => Classical.choose (hits i)
  have spec (i : Nat) : (i ≤ first i ∧ defect k (first i) ≠ 0) ∧
      ∀ j < first i, ¬ (i ≤ j ∧ defect k j ≠ 0) := Classical.choose_spec (hits i)
  have unit (i : Nat) : defect k (first i) = 1 ∨ defect k (first i) = -1 := by
    have nz := (spec i).1.2
    rcases defect_range bound (first i) with h | h | h <;> omega
  refine ⟨fun i => defect k (first i), unit, ?_⟩
  intro i
  change 2 * defect k i = defect k (first i) - defect k (first (i+1))
  have now := spec i
  have later := spec (i+1)
  by_cases zero : defect k i = 0
  · have greater : i < first i := by
      have ne : first i ≠ i := fun eq => now.1.2 (by rw [eq, zero])
      omega
    have eq : first i = first (i+1) := by
      apply Nat.le_antisymm
      · apply Nat.le_of_not_gt
        intro wrong
        exact now.2 _ wrong ⟨by omega, later.1.2⟩
      · apply Nat.le_of_not_gt
        intro wrong
        exact later.2 _ wrong ⟨greater, now.1.2⟩
    rw [zero, eq]
    omega
  · have immediate : first i = i := by
      apply Nat.le_antisymm _ now.1.1
      apply Nat.le_of_not_gt
      intro wrong
      exact now.2 i wrong ⟨Nat.le_refl _, zero⟩
    let n := first (i+1) - (i+1)
    have next : i+1+n = first (i+1) := by dsimp [n]; omega
    have skip (s : Nat) (hs : s < n) : defect k (i+1+s) = 0 := by
      apply Classical.byContradiction
      intro nonzero
      exact later.2 _ (by omega) ⟨by omega, nonzero⟩
    have different := no_equal_endpoints bound i n zero skip
    rw [next] at different
    have u := unit i
    rw [immediate] at u ⊢
    have v := unit (i+1)
    omega

/-- Scaled finite errors of any signed itinerary obey a sharper bound
than endpoint comparison alone gives. Induction keeps the initial sign,
which fixes the direction of the first possible change. -/
theorem signed_error {k σ : Nat → Int}
    (unit : ∀ i, σ i = 1 ∨ σ i = -1)
    (link : ∀ i, 2 * defect k i = σ i - σ (i+1)) (i n : Nat) :
    let B : Int := (9^n : Nat);
    let A := 2 * displacement k i (n+1) - B * σ i;
    -B ≤ A ∧ A ≤ B := by
  dsimp only
  induction n generalizing i with
  | zero =>
    change -1 ≤ 2*defect k i - 1 * σ i ∧ 2*defect k i - 1 * σ i ≤ 1
    rw [link i]
    have := unit (i+1)
    omega
  | succ n ih =>
    specialize ih (i+1)
    let B : Int := (9^n : Nat)
    have scale : ((9^(n+1) : Nat) : Int) = 9*B := by
      simp [B, Nat.pow_succ', Int.natCast_mul]
    have bounded : -B ≤ B*σ (i+1) ∧ B*σ (i+1) ≤ B := by
      have pos : 0 ≤ B := Int.natCast_nonneg _
      rcases unit (i+1) with h | h <;> rw [h] <;> omega
    have id : 2*displacement k i (n+2) - 9*B*σ i =
        8*(2*displacement k (i+1) (n+1)-B*σ (i+1)) - B*σ (i+1) := by
      have weighted := congrArg (fun t : Int => (9*B)*t) (link i)
      rw [first_step, scale]
      grind only
    rw [scale, id]
    change -B ≤ 2*displacement k (i+1) (n+1)-B*σ (i+1) ∧
      2*displacement k (i+1) (n+1)-B*σ (i+1) ≤ B at ih
    omega

/-- The sign selects the side of the nearest integer already at finite
depth. Positive sign gives a nonnegative displacement, negative sign a
nonpositive displacement. -/
theorem oriented_error {k σ : Nat → Int}
    (unit : ∀ i, σ i = 1 ∨ σ i = -1)
    (link : ∀ i, 2 * defect k i = σ i - σ (i+1)) (i n : Nat) :
    0 ≤ σ i * displacement k i (n+1) ∧
      σ i * displacement k i (n+1) ≤ (9^n : Nat) := by
  have bound := signed_error unit link i n
  dsimp only at bound
  rcases unit i with h | h <;> rw [h] at bound ⊢ <;> omega

theorem finite_error {k σ : Nat → Int}
    (unit : ∀ i, σ i = 1 ∨ σ i = -1)
    (link : ∀ i, 2 * defect k i = σ i - σ (i+1)) (i n : Nat) :
    (displacement k i (n+1)).natAbs ≤ 9^n := by
  have h := signed_error unit link i n
  dsimp only at h
  rcases unit i with hσ | hσ <;> rw [hσ] at h <;> omega

theorem shadow_of_signed {k σ : Nat → Int}
    (unit : ∀ i, σ i = 1 ∨ σ i = -1)
    (link : ∀ i, 2 * defect k i = σ i - σ (i+1)) : Shadow k := by
  intro i n
  cases n with
  | zero => simp [displacement]
  | succ n =>
    have lim := finite_error unit link i n
    exact Nat.le_trans (Nat.mul_le_mul_left 9 lim) (by rw [Nat.pow_succ' (m := 9)]; exact Nat.le_add_left _ _)

theorem path_of_shadow {k : Nat → Int} (bound : Shadow k) (pos : 0 < k 0) :
    ∃ w e : Nat → Nat, (∀ n, CollatzBalancedPairs.Path w e n) ∧
      ∀ i, (w i : Int) = 8*k i - (e i : Int) := by
  have states := state_cofinal bound ⟨0, by omega⟩
  have often := CollatzNearestInteger.defects_cofinal states
  obtain ⟨σ, unit, link⟩ := signs_of_shadow bound often
  obtain ⟨w,e,path,values,_⟩ := CollatzNearestInteger.decode unit link pos
  exact ⟨w,e,path,values⟩

/-- A characterization using powers of integers and no real parameters. -/
theorem integer_shadow_iff :
    (∃ w e : Nat → Nat, ∀ n, CollatzBalancedPairs.Path w e n) ↔
    ∃ k : Nat → Int, 0 < k 0 ∧ Shadow k := by
  constructor
  · rintro ⟨w,e,path⟩
    obtain ⟨k,σ,unit,_,_,link,pos⟩ := CollatzNearestInteger.to_signed path
    exact ⟨k,pos,shadow_of_signed unit link⟩
  · rintro ⟨k,pos,bound⟩
    obtain ⟨w,e,path,_⟩ := path_of_shadow bound pos
    exact ⟨w,e,path⟩

end CollatzNearestSigns
