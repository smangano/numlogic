import Std

/-!
# Separating the alternating-word clock on mixed-radix spellings

After a binary prefix of value `w`, a suffix of `t` zero trits represents
`3^t*w`. Claude's alternating double-step count at this input is the base-64
valuation of `17*3^t*w+8`. Any one of finitely many suffixes can have an
arbitrarily large count while the other counts remain uniformly bounded.
-/

namespace CollatzAlternatingValuation

/-- Number of factors of 64 in a positive integer; the value at zero is a convention. -/
def blocks (n : Nat) : Nat :=
  if h : 0 < n ∧ 64 ∣ n then blocks (n/64) + 1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self h.1 (by decide)

theorem blocks_spec (n k : Nat) (pos : 0 < n) : k ≤ blocks n ↔ 64^k ∣ n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [blocks, Nat.pow_succ']
    by_cases h : 64 ∣ n
    · rw [dif_pos ⟨pos, h⟩, Nat.add_le_add_iff_right]
      have eq := Nat.mul_div_cancel_left' h
      have smaller : 0 < n/64 := Nat.div_pos (Nat.le_of_dvd pos h) (by decide)
      rw [ih (n/64) smaller]
      conv => rhs; rw [← eq]
      exact (Nat.mul_dvd_mul_iff_left (by decide)).symm
    · rw [dif_neg (by simp [h])]
      constructor
      · omega
      · intro d
        exact False.elim (h (Nat.dvd_trans (Nat.dvd_mul_right 64 (64^k)) d))

def clock (w t : Nat) : Nat := blocks (17*3^t*w+8)

/-- The label-0 update `8u ↦ 9u` followed by the label-1 update
`8v+7 ↦ 9v+8`. -/
def doubleStep (w y : Nat) : Prop :=
  ∃ u v, w = 8*u ∧ 9*u = 8*v+7 ∧ y = 9*v+8

def runs : Nat → Nat → Prop
  | 0, _ => True
  | k+1, w => ∃ y, doubleStep w y ∧ runs k y

private theorem shape (w : Nat) (div : 64 ∣ 17*w+8) :
    ∃ y, doubleStep w y := by
  obtain ⟨m, hm⟩ := div
  have h : 64 ∣ w+8 := by
    refine ⟨49*m - (13*w+6), ?_⟩
    omega
  obtain ⟨q, hq⟩ := h
  refine ⟨81*(q-1)+71, 8*(q-1)+7, 9*(q-1)+7, ?_, ?_, ?_⟩ <;> omega

private theorem next_div (w y k : Nat) (step : doubleStep w y) :
    64^(k+1) ∣ 17*w+8 ↔ 64^k ∣ 17*y+8 := by
  obtain ⟨u,v,hw,hu,hy⟩ := step
  have scaled : 81*(17*w+8) = 64*(17*y+8) := by omega
  have cop := (show Nat.Coprime 64 81 by decide).pow_left (k+1)
  constructor
  · intro h
    have multiplied := Nat.dvd_mul_left_of_dvd h 81
    rw [scaled, Nat.pow_succ'] at multiplied
    exact (Nat.mul_dvd_mul_iff_left (by decide)).mp multiplied
  · intro h
    apply cop.dvd_of_dvd_mul_left
    rw [scaled, Nat.pow_succ']
    exact (Nat.mul_dvd_mul_iff_left (by decide)).mpr h

private theorem runs_div (n k : Nat) : runs k n ↔ 64^k ∣ 17*n+8 := by
  induction k generalizing n with
  | zero => simp [runs]
  | succ k ih =>
    constructor
    · rintro ⟨y, step, rest⟩
      exact (next_div n y k step).mpr ((ih y).mp rest)
    · intro h
      have first := Nat.dvd_trans (Nat.pow_dvd_pow 64 (show 1 ≤ k+1 by omega)) h
      simp only [Nat.pow_one] at first
      obtain ⟨y, step⟩ := shape n first
      exact ⟨y, step, (ih y).mpr ((next_div n y k step).mp h)⟩

/-- From the number denoted by the mixed word, at least `k` alternating
double steps are possible exactly when its clock is at least `k`. -/
theorem runs_iff (w t k : Nat) : runs k (3^t*w) ↔ k ≤ clock w t := by
  unfold clock
  rw [blocks_spec _ _ (by omega), runs_div, Nat.mul_assoc]

private theorem odd_lift (a base lower k : Nat) (odd : a%2=1) :
    ∃ w ≥ lower, 2^k ∣ a*w+base := by
  induction k with
  | zero => exact ⟨lower, Nat.le_refl _, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw, q, eq⟩ := ih
    by_cases even : q%2 = 0
    · refine ⟨w, hw, q/2, ?_⟩
      have hq : q = 2*(q/2) := by omega
      calc a*w+base = 2^k*q := eq
           _ = 2^(k+1)*(q/2) := by rw [Nat.pow_succ, Nat.mul_assoc, ← hq]
    · refine ⟨w+2^k, Nat.le_trans hw (Nat.le_add_right _ _), (q+a)/2, ?_⟩
      have hq : q+a = 2*((q+a)/2) := by omega
      calc a*(w+2^k)+base = (a*w+base)+2^k*a := by rw [Nat.mul_add]; ac_rfl
           _ = 2^k*(q+a) := by rw [eq, Nat.mul_add]
           _ = 2^(k+1)*((q+a)/2) := by rw [Nat.pow_succ, Nat.mul_assoc, ← hq]

private theorem power_three_odd (i : Nat) : 3^i % 2 = 1 := by
  rw [Nat.pow_mod 3 i 2]; simp

private theorem collision (w i j m : Nat)
    (hi : m ∣ 17*3^i*w+8) (hj : m ∣ 17*3^j*w+8)
    (bi : 8*3^i < m) (bj : 8*3^j < m) : i = j := by
  have eq : (17*3^i*w+8)*3^j + 8*3^i = (17*3^j*w+8)*3^i + 8*3^j := by
    simp only [Nat.add_mul]; ac_rfl
  have left := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hi (3^j))
  have right := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hj (3^i))
  have residues := congrArg (· % m) eq
  change (_ + 8*3^i) % m = (_ + 8*3^j) % m at residues
  rw [Nat.add_mod _ (8*3^i), Nat.add_mod _ (8*3^j), left, right,
    Nat.zero_add, Nat.zero_add, Nat.mod_mod, Nat.mod_mod,
    Nat.mod_eq_of_lt bi, Nat.mod_eq_of_lt bj] at residues
  have p : 3^i = 3^j := by omega
  by_cases lt : i < j
  · have := Nat.pow_lt_pow_of_lt (a := 3) (by decide) lt; omega
  by_cases gt : j < i
  · have := Nat.pow_lt_pow_of_lt (a := 3) (by decide) gt; omega
  omega

/-- For suffixes of length at most `N`, choose any column. Its clock can
exceed any target on arbitrarily large binary prefixes, while all the other
columns have clock at most `N` on that same prefix. -/
theorem isolated_clock (N i target lower : Nat) (hi : i ≤ N) :
    ∃ w ≥ lower, target ≤ clock w i ∧ ∀ j ≤ N, j ≠ i → clock w j ≤ N := by
  let k := max target (N+1)
  have odd : (17*3^i)%2 = 1 := by rw [Nat.mul_mod]; simp [power_three_odd]
  obtain ⟨w, hw, div⟩ := odd_lift (17*3^i) 8 lower (6*k) odd
  rw [Nat.pow_mul] at div
  change 64^k ∣ 17*3^i*w+8 at div
  have dk := (blocks_spec _ _ (by omega)).mpr div
  refine ⟨w, hw, Nat.le_trans (Nat.le_max_left ..) dk, ?_⟩
  intro j hj hdiff
  apply Nat.le_of_not_lt
  intro fail
  have di := Nat.dvd_trans (Nat.pow_dvd_pow 64 (Nat.le_max_right target (N+1))) div
  have dj := (blocks_spec (17*3^j*w+8) (N+1) (by omega)).mp (fail)
  have bound (s : Nat) (hs : s ≤ N) : 8*3^s < 64^(N+1) := by
    have h := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) hs)
      (Nat.pow_le_pow_left (by decide : 3 ≤ 64) N)
    have hp := Nat.pow_pos (by decide : 0 < 64) (n := N)
    rw [Nat.pow_succ]; omega
  exact hdiff (collision w j i (64^(N+1)) dj di (bound j hj) (bound i hi))

/-- An `h`-trit suffix of value `j < 3^h`, including leading zero trits. -/
def suffixClock (w h j : Nat) := blocks (17*(3^h*w+j)+8)

theorem suffix_runs_iff (w h j k : Nat) :
    runs k (3^h*w+j) ↔ k ≤ suffixClock w h j := by
  unfold suffixClock
  rw [runs_div, blocks_spec _ _ (by omega)]

private theorem suffix_collision (n a b k : Nat) (lt : a < b)
    (da : 64^k ∣ 17*(n+a)+8) (db : 64^k ∣ 17*(n+b)+8) :
    64^k ∣ b-a := by
  have eq : 17*(n+b)+8 = (17*(n+a)+8) + 17*(b-a) := by omega
  rw [eq] at db
  have mul := (Nat.dvd_add_right da).mp db
  exact ((show Nat.Coprime 64 17 by decide).pow_left k).dvd_of_dvd_mul_left mul

/-- Once the chosen suffix survives `k` double steps, another suffix survives
that long precisely when its digit value agrees with the chosen one modulo
`64^k`. Natural subtraction is taken in the direction of the larger index. -/
theorem suffix_threshold (w h i j k : Nat) (di : k ≤ suffixClock w h i) :
    k ≤ suffixClock w h j ↔ 64^k ∣ max i j - min i j := by
  have base := (blocks_spec (17*(3^h*w+i)+8) k (by omega)).mp di
  unfold suffixClock
  rw [blocks_spec _ _ (by omega)]
  by_cases hle : i ≤ j
  · rw [Nat.max_eq_right hle, Nat.min_eq_left hle]
    have eq : 17*(3^h*w+j)+8 = (17*(3^h*w+i)+8) + 17*(j-i) := by omega
    rw [eq, Nat.dvd_add_right base]
    exact ⟨((show Nat.Coprime 64 17 by decide).pow_left k).dvd_of_dvd_mul_left,
      fun d => Nat.dvd_mul_left_of_dvd d 17⟩
  · have lt : j < i := by omega
    rw [Nat.max_eq_left (Nat.le_of_lt lt), Nat.min_eq_right (Nat.le_of_lt lt)]
    refine ⟨fun d => suffix_collision _ j i k lt d base, ?_⟩
    intro delta
    have eq : 17*(3^h*w+i)+8 = (17*(3^h*w+j)+8) + 17*(i-j) := by omega
    rw [eq] at base
    exact (Nat.dvd_add_left (Nat.dvd_mul_left_of_dvd delta 17)).mp base

/-- For all `r` suffixes `0,…,r-1` of a common ternary length, the chosen
column can be made arbitrarily large with *every* off-diagonal count bounded
by `cap` whenever `r ≤ 64^(cap+1)`. Thus `r ≤ 64` yields exact zeroes. -/
theorem isolated_suffixes (h r i cap target lower : Nat) (_fits : r ≤ 3^h)
    (hi : i < r) (hr : r ≤ 64^(cap+1)) :
    ∃ w ≥ lower, target ≤ suffixClock w h i ∧
      ∀ j < r, j ≠ i → suffixClock w h j ≤ cap := by
  let k := max target (cap+1)
  have odd : (17*3^h)%2 = 1 := by rw [Nat.mul_mod]; simp [power_three_odd]
  obtain ⟨w, hw, div⟩ := odd_lift (17*3^h) (17*i+8) lower (6*k) odd
  rw [Nat.pow_mul] at div
  change 64^k ∣ 17*3^h*w+(17*i+8) at div
  have shape : 17*(3^h*w+i)+8 = 17*3^h*w+(17*i+8) := by
    rw [Nat.mul_add]; ac_rfl
  rw [← shape] at div
  have dk := (blocks_spec _ _ (by omega)).mpr div
  refine ⟨w, hw, Nat.le_trans (Nat.le_max_left ..) dk, ?_⟩
  intro j hj hdiff
  apply Nat.le_of_not_lt
  intro fail
  have di := Nat.dvd_trans (Nat.pow_dvd_pow 64 (Nat.le_max_right target (cap+1))) div
  have diClock := (blocks_spec _ _ (by omega)).mpr di
  have delta := (suffix_threshold w h i j (cap+1) diClock).mp fail
  have positive : 0 < max i j - min i j := by omega
  have bound := Nat.le_of_dvd positive delta
  omega

end CollatzAlternatingValuation
