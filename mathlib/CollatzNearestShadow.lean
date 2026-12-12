import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An ordinary aligned path determines a real number whose powers-of-9/8
orbit stays within 1/9 of an integer. The nested intervals used below
have endpoints given directly by the successive integer states. -/

namespace CollatzNearestShadow

private theorem no_constant_one_tail (w e : ℕ → ℕ)
    (link : ∀ n, 8 * w (n+1) = 9 * w n + e n) (n : ℕ) :
    ¬ ∀ j, e (n+j) = 1 := by
  intro ones
  have block (j : ℕ) : 8^j * (w (n+j)+1) = 9^j * (w n+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have step := link (n+j)
      rw [ones j] at step
      rw [pow_succ 8, mul_assoc, show n+(j+1) = n+j+1 by omega,
        show 8*(w (n+j+1)+1) = 9*(w (n+j)+1) by omega,
        mul_left_comm, ih, pow_succ 9]
      ring
  let j := w n+1
  have d : 8^j ∣ 9^j*(w n+1) := ⟨_, (block j).symm⟩
  have dv := (Nat.Coprime.pow j j (by decide : Nat.Coprime 8 9)).dvd_of_dvd_mul_left d
  have hle := Nat.le_of_dvd (Nat.succ_pos (w n)) dv
  have hlt : j < 8^j := Nat.lt_pow_self (by decide)
  dsimp [j] at hlt hle
  omega

/-- In addition to the nearest-integer bound, the sign of the rounding error
gives the pair label, and flooring eight times the real orbit recovers each
original integer state. -/
theorem exists_labeled_shadow (w e : ℕ → ℕ) (start : 3 ≤ w 0)
    (bit : ∀ n, e n ≤ 1) (link : ∀ n, 8 * w (n+1) = 9 * w n + e n) :
    ∃ η : ℝ, 0 < η ∧ ∀ n : ℕ, ∃ k : ℤ,
      |η * (9/8 : ℝ)^n - k| ≤ 1/9 ∧
      (e n = 1 ↔ η * (9/8 : ℝ)^n < k) ∧
      ⌊8 * (η * (9/8 : ℝ)^n)⌋ = (w n : ℤ) := by
  have step (n : ℕ) : 8 * (w (n+1) : ℝ) = 9 * (w n : ℝ) + (e n : ℝ) := by
    exact_mod_cast link n
  have digit (n : ℕ) : (e n : ℝ) ≤ 1 := by exact_mod_cast bit n
  let lo (n : ℕ) := (8/9 : ℝ)^n * w n
  let hi (n : ℕ) := (8/9 : ℝ)^n * (w n + 1 : ℝ)
  have increasing : Monotone lo := by
    apply monotone_nat_of_le_succ
    intro n
    dsimp [lo]
    rw [pow_succ, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [step n, Nat.cast_nonneg (α := ℝ) (e n)]
  have decreasing : Antitone hi := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp [hi]
    rw [pow_succ, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [step n, digit n]
  have ordered (n : ℕ) : lo n ≤ hi n := by
    dsimp [lo, hi]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have cross (i j : ℕ) : lo i ≤ hi j := by
    rcases le_total i j with h | h
    · exact (increasing h).trans (ordered j)
    · exact (ordered i).trans (decreasing h)
  let ξ := sSup (Set.range lo)
  have inner (n : ℕ) : lo n ≤ ξ ∧ ξ ≤ hi n := by
    have bd : BddAbove (Set.range lo) :=
      ⟨hi 0, by rintro _ ⟨j, rfl⟩; exact cross j 0⟩
    exact ⟨le_csSup bd (Set.mem_range_self n),
      csSup_le (Set.range_nonempty lo) (by rintro _ ⟨j,rfl⟩; exact cross j n)⟩
  have cancel (n : ℕ) : (8/9 : ℝ)^n * (9/8 : ℝ)^n = 1 := by
    rw [← mul_pow]
    norm_num
  have atState (n : ℕ) : (w n : ℝ) ≤ ξ * (9/8 : ℝ)^n ∧
      ξ * (9/8 : ℝ)^n ≤ w n + 1 := by
    have pos : 0 ≤ (9/8 : ℝ)^n := by positivity
    obtain ⟨a,b⟩ := inner n
    have first := mul_le_mul_of_nonneg_right a pos
    have last := mul_le_mul_of_nonneg_right b pos
    dsimp only [lo] at first
    dsimp only [hi] at last
    rw [mul_comm _ (w n : ℝ), mul_assoc, cancel, mul_one] at first
    rw [mul_comm _ ((w n : ℝ) + 1), mul_assoc, cancel, mul_one] at last
    exact ⟨first,last⟩
  -- An upper-endpoint equality would propagate and require an all-one tail.
  have upperStrict (n : ℕ) : ξ * (9/8 : ℝ)^n < w n + 1 := by
    apply lt_of_le_of_ne (atState n).2
    intro eq
    have forward (t : ℕ) (h : ξ * (9/8 : ℝ)^t = w t + 1) :
        ξ * (9/8 : ℝ)^(t+1) = w (t+1) + 1 ∧ e t = 1 := by
      have up := (atState (t+1)).2
      rw [pow_succ, ← mul_assoc, h] at up ⊢
      have one : (e t : ℝ) = 1 := by linarith [step t, digit t]
      exact ⟨by linarith [step t], by exact_mod_cast one⟩
    have equal (j : ℕ) : ξ * (9/8 : ℝ)^(n+j) = w (n+j) + 1 := by
      induction j with
      | zero => simpa using eq
      | succ j ih => exact (forward (n+j) ih).1
    exact no_constant_one_tail w e link n fun j => (forward _ (equal j)).2
  refine ⟨ξ/8, ?_, ?_⟩
  · have h := (atState 0).1
    simp only [pow_zero, mul_one] at h
    have s : (3 : ℝ) ≤ w 0 := by exact_mod_cast start
    linarith
  · intro n
    refine ⟨(w (n+1) : ℤ) - (w n : ℤ), ?_⟩
    push_cast
    have h := atState (n+1)
    have strict := upperStrict (n+1)
    rw [pow_succ] at strict
    rw [pow_succ] at h
    refine ⟨?_, ?_, ?_⟩
    · apply abs_le.mpr
      constructor <;> nlinarith only [h.1, h.2, step n, digit n, Nat.cast_nonneg (α := ℝ) (e n)]
    · constructor
      · intro one
        have row := step n
        rw [one] at row
        push_cast at row
        nlinarith only [row, strict]
      · intro neg
        rcases (show e n = 0 ∨ e n = 1 by have := bit n; omega) with zero | one
        · have row := step n
          rw [zero] at row
          push_cast at row
          nlinarith only [row, h.1, neg]
        · exact one
    · apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> nlinarith only [(atState n).1, upperStrict n]

theorem exists_shadow (w e : ℕ → ℕ) (start : 3 ≤ w 0)
    (bit : ∀ n, e n ≤ 1) (link : ∀ n, 8 * w (n+1) = 9 * w n + e n) :
    ∃ η : ℝ, 0 < η ∧ ∀ n : ℕ, ∃ k : ℤ, |η * (9/8 : ℝ)^n - k| ≤ 1/9 := by
  obtain ⟨η, pos, h⟩ := exists_labeled_shadow w e start bit link
  refine ⟨η, pos, fun n => ?_⟩
  obtain ⟨k, near, _⟩ := h n
  exact ⟨k, near⟩

/-- A full sequence of recovered integer states determines the real parameter. -/
theorem shadow_unique {η η' : ℝ}
    (same : ∀ n : ℕ, ⌊8 * (η * (9/8 : ℝ)^n)⌋ = ⌊8 * (η' * (9/8 : ℝ)^n)⌋) :
    η = η' := by
  have order {x y : ℝ} (agree : ∀ n : ℕ,
      ⌊8 * (x * (9/8 : ℝ)^n)⌋ = ⌊8 * (y * (9/8 : ℝ)^n)⌋) : y ≤ x := by
    by_contra! lt
    have pos : 0 < 8*(y-x) := by linarith
    obtain ⟨n, large⟩ := pow_unbounded_of_one_lt (1 / (8*(y-x))) (by norm_num : 1 < (9/8 : ℝ))
    have gap := (div_lt_iff₀ pos).mp large
    have low := Int.floor_le (8 * (x * (9/8 : ℝ)^n))
    have up := Int.lt_floor_add_one (8 * (y * (9/8 : ℝ)^n))
    rw [← agree n] at up
    nlinarith only [gap, low, up]
  exact le_antisymm (order (fun n => (same n).symm)) (order same)

/-- Necessary arcs for the signed rounding error when consecutive labels
cannot both be 1. Here k is the integer w (n+1) - w n. -/
theorem isolated_ones_arcs (w e : ℕ → ℕ) (η : ℝ)
    (link : ∀ i, 8 * w (i+1) = 9 * w i + e i)
    (no11 : ∀ i, e i + e (i+1) ≤ 1)
    (recover : ∀ i : ℕ, ⌊8 * (η * (9/8 : ℝ)^i)⌋ = (w i : ℤ)) (n : ℕ) :
    let y := η * (9/8 : ℝ)^n - ((w (n+1) : ℝ) - w n)
    (e n = 0 → 0 ≤ y ∧ y ≤ 1/17) ∧
      (e n = 1 → -(1/9) ≤ y ∧ y ≤ -(1/17)) := by
  let d (i : ℕ) := 8 * (η * (9/8 : ℝ)^i) - w i
  have band (i : ℕ) : 0 ≤ d i ∧ d i < 1 := by
    have h := Int.floor_eq_iff.mp (recover i)
    push_cast at h
    dsimp [d]
    constructor <;> linarith [h.1, h.2]
  have stepNat (i : ℕ) : 8 * (w (i+1) : ℝ) = 9 * (w i : ℝ) + (e i : ℝ) := by
    exact_mod_cast link i
  have step (i : ℕ) : 9 * d i = (e i : ℝ) + 8 * d (i+1) := by
    dsimp [d]
    rw [pow_succ]
    nlinarith only [stepNat i]
  have pair (i : ℕ) : 81 * d i ≤ 9 + 64 * d (i+2) := by
    have h : (e i : ℝ) + e (i+1) ≤ 1 := by exact_mod_cast no11 i
    linarith only [step i, step (i+1), h, Nat.cast_nonneg (α := ℝ) (e (i+1))]
  -- The length-two inequality holds on every suffix, so it bounds
  -- the supremum of the rounding remainders on the whole path.
  let M := sSup (Set.range d)
  have upper (i : ℕ) : d i ≤ M :=
    le_csSup (show BddAbove (Set.range d) from
      ⟨1, by rintro _ ⟨j,rfl⟩; exact (band j).2.le⟩) (Set.mem_range_self i)
  have self : M ≤ (9+64*M)/81 := by
    apply csSup_le (Set.range_nonempty d)
    rintro _ ⟨j,rfl⟩
    linarith only [pair j, upper (j+2)]
  have cap (i : ℕ) : d i ≤ 9/17 := by linarith only [upper i, self]
  let y := η * (9/8 : ℝ)^n - ((w (n+1) : ℝ) - w n)
  have offset : 9*y = d (n+1) - e n := by
    dsimp [d, y]
    rw [pow_succ]
    nlinarith only [stepNat n]
  change (e n = 0 → 0 ≤ y ∧ y ≤ 1/17) ∧
    (e n = 1 → -(1/9) ≤ y ∧ y ≤ -(1/17))
  constructor
  · intro zero
    rw [zero, Nat.cast_zero] at offset
    constructor <;> linarith only [offset, (band (n+1)).1, cap (n+1)]
  · intro one
    have next : e (n+1) = 0 := by have := no11 n; omega
    have smaller := step (n+1)
    rw [next, Nat.cast_zero] at smaller
    rw [one, Nat.cast_one] at offset
    constructor <;> linarith only [offset, smaller, (band (n+1)).1, cap (n+2)]

end CollatzNearestShadow
