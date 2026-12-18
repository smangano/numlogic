import CollatzAlternatingValuation

/-! A finite sum of nonnegative prefix/suffix products that pays for the
alternating clock must take unbounded values on bounded-duration inputs. -/

namespace CollatzAlternatingRank

open CollatzAlternatingValuation

/-- A natural linear representation evaluated across a prefix/suffix cut.
An affine representation in dimension d has d+1 terms after homogenizing. -/
def value (X Y : Nat → Nat → Nat) (w j : Nat) : Nat → Nat
  | 0 => 0
  | D+1 => value X Y w j D + X w D * Y D j

private theorem term_le (X Y : Nat → Nat → Nat) (w j D k : Nat)
    (hk : k < D) : X w k * Y k j ≤ value X Y w j D := by
  induction D with
  | zero => omega
  | succ D ih =>
    simp only [value]
    by_cases lt : k < D
    · have := ih lt; omega
    · have : k = D := by omega
      subst k; omega

private theorem sum_bound (X Y : Nat → Nat → Nat) (w j D B : Nat)
    (terms : ∀ k < D, X w k * Y k j ≤ B) : value X Y w j D ≤ D*B := by
  induction D with
  | zero => simp [value]
  | succ D ih =>
    simp only [value, Nat.succ_mul]
    exact Nat.add_le_add (ih fun k hk => terms k (by omega)) (terms D (by omega))

/-- There are more column indices than coordinates that could distinguish them. -/
private theorem pigeonhole (n : Nat) (f : Nat → Nat)
    (bound : ∀ i < n+1, f i < n)
    (inj : ∀ i < n+1, ∀ j < n+1, f i = f j → i = j) : False := by
  induction n generalizing f with
  | zero => have := bound 0 (by decide); omega
  | succ n ih =>
    let last := f (n+1)
    have avoid (i : Nat) (hi : i < n+1) : f i ≠ last := by
      intro h
      have := inj i (by omega) (n+1) (by omega) h
      omega
    let compress (i : Nat) := if f i < last then f i else f i - 1
    apply ih compress
    · intro i hi
      have := bound i (by omega)
      have := bound (n+1) (by omega)
      have := avoid i hi
      dsimp [compress, last] at *
      split <;> omega
    · intro i hi j hj eq
      apply inj i (by omega) j (by omega)
      have := avoid i hi
      have := avoid j hj
      dsimp [compress] at eq
      split at eq <;> split at eq <;> omega

/-- For every fixed cap B, a factored upper bound on the clock exceeds B
on some input lasting at most cap double steps. The prefix can be required
to exceed any lower cutoff. All D+1 suffixes have the same ternary length. -/
theorem unbounded_on_short_inputs (X Y : Nat → Nat → Nat) (D h cap B lower : Nat)
    (fits : D+1 ≤ 3^h) (short : D+1 ≤ 64^(cap+1))
    (pays : ∀ w ≥ lower, ∀ j < D+1, suffixClock w h j ≤ value X Y w j D) :
    ∃ w ≥ lower, ∃ j < D+1, suffixClock w h j ≤ cap ∧ B < value X Y w j D := by
  classical
  apply Classical.byContradiction
  intro failure
  have bounded (w j : Nat) (hw : w ≥ lower) (hj : j < D+1)
      (hc : suffixClock w h j ≤ cap) : value X Y w j D ≤ B := by
    apply Nat.le_of_not_gt
    intro gt
    exact failure ⟨w, hw, j, hj, hc, gt⟩
  have winner (i : Nat) (hi : i < D+1) :
      ∃ k < D, ∀ j < D+1, j ≠ i → Y k j < Y k i := by
    obtain ⟨w, hw, diag, off⟩ :=
      isolated_suffixes h (D+1) i cap (D*B+1) lower fits hi short
    have total := pays w hw i hi
    have big : ∃ k < D, B < X w k * Y k i := by
      apply Classical.byContradiction
      intro none
      have small (k : Nat) (hk : k < D) : X w k * Y k i ≤ B := by
        apply Nat.le_of_not_gt; intro gt; exact none ⟨k, hk, gt⟩
      have := sum_bound X Y w i D B small
      omega
    obtain ⟨k, hk, large⟩ := big
    refine ⟨k, hk, ?_⟩
    intro j hj ne
    have small := Nat.le_trans (term_le X Y w j D k hk) (bounded w j hw hj (off j hj ne))
    apply Nat.lt_of_not_ge
    intro rev
    have := Nat.mul_le_mul_left (X w k) rev
    omega
  let f (i : Nat) := if hi : i < D+1 then Classical.choose (winner i hi) else 0
  have spec (i : Nat) (hi : i < D+1) :
      f i < D ∧ ∀ j < D+1, j ≠ i → Y (f i) j < Y (f i) i := by
    simpa [f, hi] using Classical.choose_spec (winner i hi)
  apply pigeonhole D f (fun i hi => (spec i hi).1)
  intro i hi j hj eq
  apply Classical.byContradiction
  intro ne
  have one := (spec i hi).2 j hj (Ne.symm ne)
  have two := (spec j hj).2 i hi ne
  rw [eq] at one
  omega

/-- In particular the clock itself has no factorization of this size. -/
theorem no_exact_clock (X Y : Nat → Nat → Nat) (D h cap lower : Nat)
    (fits : D+1 ≤ 3^h) (short : D+1 ≤ 64^(cap+1)) :
    ¬ ∀ w ≥ lower, ∀ j < D+1, value X Y w j D = suffixClock w h j := by
  intro exactClock
  obtain ⟨w, hw, j, hj, hc, gt⟩ :=
    unbounded_on_short_inputs X Y D h cap cap lower fits short
      (fun w hw j hj => Nat.le_of_eq (exactClock w hw j hj).symm)
  rw [exactClock w hw j hj] at gt
  omega

private theorem finite_bound (f : Nat → Nat) (n : Nat) :
    ∃ b, ∀ i < n, f i ≤ b := by
  induction n with
  | zero => exact ⟨0, by omega⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max b (f n), ?_⟩
    intro i hi
    by_cases lt : i < n
    · exact Nat.le_trans (hb i lt) (Nat.le_max_left ..)
    · have : i = n := by omega
      simpa [this] using Nat.le_max_right b (f n)

/-- A single suffix witnesses the failure at arbitrarily large prefix values
and rank budgets. Its digit string does not depend on the budget. -/
theorem fixed_overpriced_suffix (X Y : Nat → Nat → Nat) (D h cap : Nat)
    (fits : D+1 ≤ 3^h) (short : D+1 ≤ 64^(cap+1))
    (pays : ∀ w, ∀ j < D+1, suffixClock w h j ≤ value X Y w j D) :
    ∃ j < D+1, ∀ b, ∃ w ≥ b, suffixClock w h j ≤ cap ∧ b < value X Y w j D := by
  classical
  apply Classical.byContradiction
  intro fail
  have blocked (j : Nat) (hj : j < D+1) :
      ∃ b, ¬ ∃ w ≥ b, suffixClock w h j ≤ cap ∧ b < value X Y w j D := by
    apply Classical.byContradiction
    intro none
    apply fail
    refine ⟨j, hj, fun b => ?_⟩
    apply Classical.byContradiction
    intro bad
    exact none ⟨b, bad⟩
  let budget (j : Nat) := if hj : j < D+1 then Classical.choose (blocked j hj) else 0
  obtain ⟨B, upper⟩ := finite_bound budget (D+1)
  obtain ⟨w, hw, j, hj, hc, high⟩ := unbounded_on_short_inputs X Y D h cap B B
    fits short (fun w _ => pays w)
  have bad : ¬ ∃ w ≥ budget j, suffixClock w h j ≤ cap ∧ budget j < value X Y w j D := by
    simpa [budget, hj] using Classical.choose_spec (blocked j hj)
  exact bad ⟨w, Nat.le_trans (upper j hj) hw, hc, Nat.lt_of_le_of_lt (upper j hj) high⟩

end CollatzAlternatingRank
