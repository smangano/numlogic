import CollatzNearestInteger
import CollatzNearestShadow

/-! The nearest-integer criterion for infinite aligned Collatz pairs.
The optional Mathlib layer uses real numbers for the witness and returns
ordinary natural-number states at the original clock. -/

namespace CollatzNearestEquivalence

noncomputable section

open CollatzBalancedPairs

def error (η : ℝ) (k : ℕ → ℤ) (n : ℕ) : ℝ := η * (9/8 : ℝ)^n - k n

def Tube (η : ℝ) (k : ℕ → ℤ) : Prop := ∀ n, |error η k n| ≤ 1/9

private def defect (k : ℕ → ℤ) (n : ℕ) := 8*k (n+1) - 9*k n

private theorem defect_eq (η : ℝ) (k : ℕ → ℤ) (n : ℕ) :
    (defect k n : ℝ) = 9*error η k n - 8*error η k (n+1) := by
  simp only [defect, error, pow_succ]
  push_cast
  ring

private theorem defect_bounds {η k} (h : Tube η k) (n : ℕ) :
    -1 ≤ defect k n ∧ defect k n ≤ 1 := by
  obtain ⟨a,b⟩ := abs_le.mp (h n)
  obtain ⟨c,d⟩ := abs_le.mp (h (n+1))
  have eq := defect_eq η k n
  have lo : (-2 : ℝ) < defect k n := by linarith
  have hi : (defect k n : ℝ) < 2 := by linarith
  have l : (-2 : ℤ) < defect k n := by exact_mod_cast lo
  have u : defect k n < (2 : ℤ) := by exact_mod_cast hi
  omega

/-- A positive witness has a positive rounded integer at every index,
including index zero. A rounded zero would propagate forever. -/
theorem rounded_pos {η k} (pos : 0 < η) (h : Tube η k) (i : ℕ) : 0 < k i := by
  have nonneg (n : ℕ) : 0 ≤ k n := by
    have upper := (abs_le.mp (h n)).2
    have x : 0 < η*(9/8 : ℝ)^n := by positivity
    unfold error at upper
    have lower : (-1 : ℝ) < k n := by linarith
    have lower' : (-1 : ℤ) < k n := by exact_mod_cast lower
    omega
  by_contra! hz
  have zero (t : ℕ) : k (i+t) = 0 := by
    induction t with
    | zero => have := nonneg i; simpa using (show k i = 0 by omega)
    | succ t ih =>
      have db := defect_bounds h (i+t)
      simp only [defect, ih, mul_zero, sub_zero] at db
      change k (i+t+1) = 0
      omega
  have x : 0 < η*(9/8 : ℝ)^i := by positivity
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (1/(η*(9/8 : ℝ)^i)) (by norm_num : 1 < (9/8 : ℝ))
  have big := (div_lt_iff₀ x).mp ht
  have small := (abs_le.mp (h (i+t))).2
  simp only [error, zero, Int.cast_zero, sub_zero, pow_add] at small
  linarith only [small, big, mul_assoc η ((9/8 : ℝ)^i) ((9/8 : ℝ)^t),
    mul_comm ((9/8 : ℝ)^t) (η*(9/8 : ℝ)^i)]

/-- An exact hit would force all subsequent defects to vanish. -/
theorem error_ne_zero {η k} (pos : 0 < η) (h : Tube η k) (i : ℕ) :
    error η k i ≠ 0 := by
  intro z
  have step (j : ℕ) (zero : error η k j = 0) :
      defect k j = 0 ∧ error η k (j+1) = 0 := by
    have eq := defect_eq η k j
    obtain ⟨lo,hi⟩ := abs_le.mp (h (j+1))
    have a : (-1 : ℝ) < defect k j := by linarith
    have b : (defect k j : ℝ) < 1 := by linarith
    have a' : (-1 : ℤ) < defect k j := by exact_mod_cast a
    have b' : defect k j < (1 : ℤ) := by exact_mod_cast b
    have d : defect k j = 0 := by omega
    rw [d, Int.cast_zero] at eq
    exact ⟨d, by linarith⟩
  have later (t : ℕ) : error η k (i+t) = 0 := by
    induction t with
    | zero => simpa using z
    | succ t ih => exact (step (i+t) ih).2
  obtain ⟨j, hj, ne⟩ := CollatzNearestInteger.defects_cofinal (k := k)
    (fun T => ⟨T, le_rfl, ne_of_gt (rounded_pos pos h T)⟩) i
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hj
  exact ne (step (i+t) (later t)).1

private def side (x : ℝ) : ℤ := if x < 0 then -1 else 1

private theorem sign_step {η k} (pos : 0 < η) (h : Tube η k) (i : ℕ) :
    2 * defect k i = side (error η k i) - side (error η k (i+1)) := by
  have b := defect_bounds h i
  have eq := defect_eq η k i
  obtain ⟨lo,hi⟩ := abs_le.mp (h i)
  obtain ⟨lo',hi'⟩ := abs_le.mp (h (i+1))
  have non' := error_ne_zero pos h (i+1)
  rcases (show defect k i = -1 ∨ defect k i = 0 ∨ defect k i = 1 by omega) with d|d|d
  all_goals rw [d] at eq ⊢; push_cast at eq
  · have a : error η k i < 0 := by linarith
    have b' : ¬ error η k (i+1) < 0 := by linarith
    simp [side, a, b']
  · by_cases a : error η k i < 0
    · have b' : error η k (i+1) < 0 := by linarith
      simp [side,a,b']
    · have b' : ¬ error η k (i+1) < 0 := by linarith
      simp [side,a,b']
  · have a : ¬ error η k i < 0 := by linarith
    have b' : error η k (i+1) < 0 := by rcases lt_or_gt_of_ne non' with z|z <;> linarith
    simp [side,a,b']

/-- Neither endpoint of the closed tube occurs on a positive, infinite
real witness. At either endpoint the next error would be exactly zero. -/
theorem strict_tube {η k} (pos : 0 < η) (h : Tube η k) (i : ℕ) :
    |error η k i| < 1/9 := by
  have eq := defect_eq η k i
  have db := defect_bounds h i
  obtain ⟨lo,hi⟩ := abs_le.mp (h i)
  obtain ⟨lo',hi'⟩ := abs_le.mp (h (i+1))
  have ne := error_ne_zero pos h (i+1)
  rcases (show defect k i = -1 ∨ defect k i = 0 ∨ defect k i = 1 by omega) with d|d|d
  all_goals rw [d] at eq; push_cast at eq
  all_goals apply abs_lt.mpr; rcases lt_or_gt_of_ne ne with next | next <;> constructor <;> linarith

/-- Exact decoding. The sign of the rounding error picks the pair label,
and a single floor gives the boundary state without shifting the orbit. -/
theorem decode_tube {η k} (pos : 0 < η) (h : Tube η k) :
    ∃ w e : ℕ → ℕ, (∀ n, Path w e n) ∧
      (∀ i, (w i : ℤ) = ⌊8*(η*(9/8 : ℝ)^i)⌋) ∧
      (∀ i, e i = 1 ↔ error η k i < 0) := by
  let σ := fun i => side (error η k i)
  have signs (i : ℕ) : σ i = 1 ∨ σ i = -1 := by dsimp [σ,side]; split <;> simp
  obtain ⟨w,e,path,state,label⟩ := CollatzNearestInteger.decode signs (sign_step pos h) (rounded_pos pos h 0)
  have row (i : ℕ) : e i = 1 ↔ error η k i < 0 := by
    have eq := label i
    by_cases neg : error η k i < 0
    · simp [σ, side, neg] at eq
      exact ⟨fun _ => neg, fun _ => by omega⟩
    · simp [σ, side, neg] at eq
      exact ⟨fun _ => by omega, fun z => (neg z).elim⟩
  refine ⟨w,e,path,?_,row⟩
  intro i
  apply Eq.symm
  apply Int.floor_eq_iff.mpr
  have st : (w i : ℝ) = 8*(k i : ℝ) - e i := by exact_mod_cast state i
  have ⟨lo,hi⟩ := abs_le.mp (h i)
  have bit := (path (i+1)).bit i (by omega)
  by_cases neg : error η k i < 0
  · have one := (row i).mpr neg
    simp only [one, Nat.cast_one] at st
    unfold error at *
    push_cast
    constructor <;> linarith
  · have zero : e i = 0 := by have := (row i).not.mpr neg; omega
    simp only [zero, Nat.cast_zero] at st
    unfold error at *
    push_cast
    constructor <;> linarith

theorem aligned_iff_nearest :
    (∃ w e : ℕ → ℕ, ∀ n, Path w e n) ↔
      ∃ η : ℝ, 0 < η ∧ ∀ n : ℕ, ∃ k : ℤ, |η*(9/8 : ℝ)^n-k| ≤ 1/9 := by
  constructor
  · rintro ⟨w,e,path⟩
    exact CollatzNearestShadow.exists_shadow w e (path 0).start
      (fun i => (path (i+1)).bit i (by omega)) (fun i => (path (i+1)).link i (by omega))
  · rintro ⟨η,pos,near⟩
    choose k hk using near
    obtain ⟨w,e,path,_,_⟩ := decode_tube (k := k) pos hk
    exact ⟨w,e,path⟩

/-- Consecutive label-1 pairs are equivalent to consecutive negative
rounding errors. This is a necessary and sufficient real criterion. -/
theorem no11_iff_nearest :
    (∃ w e : ℕ → ℕ, (∀ n, Path w e n) ∧ ∀ i, e i + e (i+1) ≤ 1) ↔
    ∃ (η : ℝ) (k : ℕ → ℤ), 0 < η ∧ Tube η k ∧
      ∀ i, 0 ≤ error η k i ∨ 0 ≤ error η k (i+1) := by
  constructor
  · rintro ⟨w,e,path,no11⟩
    obtain ⟨η,pos,shadow⟩ := CollatzNearestShadow.exists_labeled_shadow w e (path 0).start
      (fun i => (path (i+1)).bit i (by omega)) (fun i => (path (i+1)).link i (by omega))
    choose k hk using shadow
    refine ⟨η,k,pos,fun i => (hk i).1,fun i => ?_⟩
    by_contra! negative
    have one (t : ℕ) (neg : error η k t < 0) : e t = 1 :=
      (hk t).2.1.mpr (by simpa [error, sub_neg] using neg)
    have x := one i negative.1
    have y := one (i+1) negative.2
    have := no11 i
    omega
  · rintro ⟨η,k,pos,h,signs⟩
    obtain ⟨w,e,path,_,label⟩ := decode_tube pos h
    refine ⟨w,e,path,fun i => ?_⟩
    have a := (path (i+1)).bit i (by omega)
    have b := (path (i+2)).bit (i+1) (by omega)
    rcases signs i with s|s
    · have := (label i).not.mpr (not_lt.mpr s)
      omega
    · have := (label (i+1)).not.mpr (not_lt.mpr s)
      omega

end

end CollatzNearestEquivalence
