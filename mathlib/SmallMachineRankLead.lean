import CollatzPowerPrefixes
import SmallMachineRankRoot

/-!
# Prescribing a prefix and a length class in the basin of 1 for 3x−1

Section 6.2 of low-linear-wait.md. We work with integer powers instead of
logarithms. Repeating a sufficiently close ratio D times lets us place a
power strictly inside a prescribed bin while retaining a length class.
Scaling the strict inequalities absorbs both additive errors in the
inverse construction.
-/

namespace SmallMachineRank.Basin

/-- Obtain a ratio 3^m / 2^d strictly above one with small overshoot. -/
private theorem close_ratio (a : ℕ) :
    ∃ m d : ℕ, 2^d < 3^m ∧ a * 3^m < (a+1) * 2^d := by
  obtain ⟨m, v, _, _, bin⟩ := CollatzPowerPrefixes.arbitrary_prefix (2^a) 1
    (Nat.pow_pos (by decide))
  have lo := Nat.div_mul_le_self (3^m) (2^(v+1))
  rw [bin, ← Nat.pow_add] at lo
  have hi : 3^m < (2^a+1)*2^(v+1) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp
    rw [bin]
    omega
  refine ⟨m, a+(v+1), Nat.lt_of_le_of_ne lo ?_, ?_⟩
  · have odd : 3^m % 2 = 1 := by rw [Nat.pow_mod, show 3%2 = 1 by decide, Nat.one_pow]
    have even : 2^(a+(v+1)) % 2 = 0 := by
      rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_mod_left]
    omega
  · rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at hi
    have h := Nat.mul_le_mul_left a (Nat.le_of_lt hi)
    rw [Nat.mul_add] at h
    have gap := Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := a))
      (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^(v+1))
    rw [← Nat.pow_add] at gap
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- A ratio close to one stays close when raised to the Dth power.
The linear bound on its reciprocal follows by induction. -/
private theorem close_power (F D : ℕ) (hd : 0 < D) :
    ∃ m d : ℕ, (2^d)^D < (3^m)^D ∧ F * (3^m)^D < (F+1) * (2^d)^D := by
  let a := D*(F+2)
  obtain ⟨m,d,lt,close⟩ := close_ratio a
  let X := 3^m
  let Y := 2^d
  have gap : Y < X := lt
  change a*X < (a+1)*Y at close
  rw [Nat.add_mul, Nat.one_mul] at close
  have bound (i : ℕ) (hi : i ≤ a) : (a-i)*X^i ≤ a*Y^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step : (a-(i+1))*X ≤ (a-i)*Y := by
        have h := Nat.mul_le_mul_left (i+1) (Nat.le_of_lt gap)
        have e1 : a*X = (a-(i+1))*X + (i+1)*X := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hi]
        have e2 : a*Y = (a-i)*Y + i*Y := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        rw [Nat.succ_mul] at h
        omega
      calc
        _ = (a-(i+1))*X*X^i := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (a-i)*Y*X^i := Nat.mul_le_mul_right _ step
        _ = (a-i)*X^i*Y := by ac_rfl
        _ ≤ a*Y^i*Y := Nat.mul_le_mul_right _ (ih (by omega))
        _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]
  have ltD := Nat.pow_lt_pow_left gap (Nat.ne_of_gt hd)
  have eq : a = D*(F+1)+D := Nat.mul_succ _ _
  have boundD : (F+1)*X^D ≤ (F+2)*Y^D := by
    have h := bound D (by omega)
    rw [show a-D = D*(F+1) by omega] at h
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact h
  refine ⟨m, d, ltD, ?_⟩
  change F*X^D < (F+1)*Y^D
  rw [Nat.succ_mul, Nat.succ_mul (F+1)] at boundD
  omega

/-- Place 2^(k+w) strictly inside the bin at a ternary scale 3^(s+j).
The freely chosen exponents j and w are multiples of D. -/
private theorem interior_bin (F D k s l : ℕ) (hd : 0 < D) :
    ∃ j w : ℕ, j % D = 0 ∧ w % D = 0 ∧
      F * (3^(s+j) * 2^l) < 2^(k+w) ∧
      2^(k+w) < (F+1) * (3^(s+j) * 2^l) := by
  obtain ⟨m,d,lt,close⟩ := close_power F D hd
  let b := (F+1)*(3^s*2^l)
  let w := b*D
  have hb : 0 < b := Nat.mul_pos (Nat.succ_pos _)
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have start : b ≤ 2^(k+w) := Nat.le_trans
    (Nat.le_trans (Nat.le_mul_of_pos_right _ hd) (Nat.le_add_left _ k))
    (Nat.le_of_lt Nat.lt_two_pow_self)
  obtain ⟨t, top, bot⟩ := CollatzPowerPrefixes.cross F b (2^(k+w)) ((3^m)^D)
    ((2^d)^D) hb start (Nat.pow_pos (Nat.pow_pos (by decide))) lt close
  refine ⟨m*(D*t), w+d*(D*t), ?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_left_comm, Nat.mul_mod_right]
  · rw [Nat.add_mod, Nat.mul_left_comm d D, Nat.mul_mod_right,
        show w % D = 0 from Nat.mul_mod_left _ _, Nat.zero_add, Nat.zero_mod]
  · apply Nat.lt_of_mul_lt_mul_left (a := F+1)
    rw [Nat.pow_add 3 s, ← Nat.add_assoc k, Nat.pow_add 2 (k+w), Nat.pow_mul 3 m,
        Nat.pow_mul _ D t, Nat.pow_mul 2 d, Nat.pow_mul _ D t]
    calc
      _ = F*(b*((3^m)^D)^t) := by dsimp [b]; ac_rfl
      _ < _ := bot
  · rw [Nat.pow_add 3 s, ← Nat.add_assoc k, Nat.pow_add 2 (k+w), Nat.pow_mul 3 m,
        Nat.pow_mul _ D t, Nat.pow_mul 2 d, Nat.pow_mul _ D t]
    calc
      _ < b*((3^m)^D)^t := top
      _ = _ := by dsimp [b]; ac_rfl

private theorem quotient_of_mod {x y p : ℕ} (le : y ≤ x) (eq : x%p = y%p) :
    ∃ z : ℕ, x = y+p*z := by
  obtain ⟨z, hz⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq eq)
  exact ⟨z, by omega⟩

private theorem mag_add (x t u : ℕ) : mag x (t+u) = mag (mag x t) u := by
  induction u with
  | zero => rfl
  | succ u ih => rw [← Nat.add_assoc, mag_succ, ih, mag_succ]

private theorem halve_run (k x : ℕ) : mag (2^k*x) k = x := by
  induction k generalizing x with
  | zero => rw [Nat.pow_zero, Nat.one_mul]; rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm, mag_succ]
    have prev : mag (2^k*x*2) k = x*2 := by rw [Nat.mul_assoc]; exact ih (x*2)
    rw [prev, shadow]
    split <;> omega

private theorem odd_run (j x : ℕ) : mag (1+2^j*x) j = 1+3^j*x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_assoc, mag_succ, ih, Nat.pow_succ,
        ← Nat.mul_assoc, Nat.mul_right_comm (3^j) 2, Nat.mul_right_comm (3^j) 3, shadow]
    split <;> omega

/-- Parameter z encodes a large power of two in the unit class.
The first k halvings are followed by j odd steps and A halvings. -/
private theorem endpoint (s k j A z : ℕ) (hz : 2^A = 1+3^(s+j)*z) :
    ∃ Z : ℕ, Z % 3^s = 2^k % 3^s ∧ mag Z (k+j+A) = 1 ∧
      3^j * Z + 2^(k+j) = 2^(k+j+A) + 2^k * 3^j := by
  let U := 1+2^j*(3^s*z)
  refine ⟨2^k*U, ?_, ?_, ?_⟩
  · rw [show 2^k*U = 2^k+3^s*(2^k*2^j*z) by dsimp [U]; ring, Nat.add_mul_mod_self_left]
  · rw [mag_add, mag_add, halve_run]
    have h : mag U j = 2^A := by
      dsimp [U]
      rw [odd_run, hz, Nat.pow_add]
      ac_rfl
    rw [h]
    simpa only [Nat.mul_one] using halve_run A 1
  · dsimp [U]
    rw [Nat.pow_add 2 (k+j), hz, Nat.pow_add 2 k, Nat.pow_add 3 s]
    ring

/-- Scaling a strict integer inequality by 2^R gives at least 2^R
units of slack on each side, enough for the additive corrections. -/
private theorem absorb (M s F k j l w A Z : ℕ)
    (lo : F * (3^(s+j) * 2^l) < 2^(k+w))
    (hi : 2^(k+w) < (F+1) * (3^(s+j) * 2^l))
    (large : w + 3^j*M + 2^(k+j) + 2^k*3^j ≤ A)
    (eq : 3^j * Z + 2^(k+j) = 2^(k+j+A) + 2^k * 3^j) :
    M + 3^s*(F*2^(l+(j+A-w))) < Z ∧
    Z < M + 3^s*((F+1)*2^(l+(j+A-w))) := by
  let R := j+A-w
  have enough : 3^j*M + 2^(k+j) + 2^k*3^j < 2^R :=
    Nat.lt_of_le_of_lt (by dsimp [R]; omega) Nat.lt_two_pow_self
  have hR : w ≤ j + A := by
    have nonneg := Nat.zero_le (2^(k+j))
    omega
  have shift : 2^(k+w) * 2^R = 2^(k+j+A) := by
    rw [← Nat.pow_add, show k+w+R = k+j+A by dsimp [R]; omega]
  have scale (G : ℕ) :
      G*(3^(s+j)*2^l) * 2^R = 3^j*(3^s*(G*2^(l+R))) := by
    rw [Nat.pow_add 3 s, Nat.pow_add 2 l]
    ring
  have lower := Nat.mul_le_mul_right (2^R)
    (show F*(3^(s+j)*2^l)+1 ≤ 2^(k+w) from lo)
  have upper := Nat.mul_le_mul_right (2^R)
    (show 2^(k+w)+1 ≤ (F+1)*(3^(s+j)*2^l) from hi)
  rw [Nat.add_mul, Nat.one_mul, shift, scale] at lower upper
  dsimp only [R] at enough lower upper
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := 3^j)
    rw [Nat.mul_add]
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a := 3^j)
    rw [Nat.mul_add]
    have h := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) enough
    calc
      _ ≤ 3^j*Z + 2^(k+j) := Nat.le_add_right _ _
      _ = _ := eq
      _ < 2^(k+j+A) + 2^(j+A-w) := Nat.add_lt_add_left h _
      _ ≤ _ := Nat.le_trans upper (Nat.le_add_left _ _)

/-- Any prescribed leading digits F and residue of the remaining bit count
can occur on an extension b that takes M + 3^s b to 1 under the shadow map. -/
theorem lead (M s F D l : ℕ) (hm : s = 0 ∨ M % 3 ≠ 0) (hf : 0 < F) (hd : 0 < D) :
    ∃ b n t : ℕ, n % D = l % D ∧ b / 2^n = F ∧ mag (M + 3^s * b) t = 1 := by
  obtain ⟨k, hM⟩ := power_unit M s hm
  obtain ⟨j, w, hj, hw, lo, hi⟩ := interior_bin F D k s l hd
  obtain ⟨A, large, hA, unit⟩ := period_large (s+j) D
    (w + 3^j*M + 2^(k+j) + 2^k*3^j) hd
  obtain ⟨z,hz⟩ := quotient_of_mod (Nat.pow_pos (by decide) : 0 < 2^A) unit
  obtain ⟨Z, residue, orbit, eq⟩ := endpoint s k j A z hz
  obtain ⟨lower, upper⟩ := absorb M s F k j l w A Z lo hi large eq
  let n := l+(j+A-w)
  have above : M < Z := Nat.lt_trans (Nat.lt_add_of_pos_right
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos hf (Nat.pow_pos (by decide))))) lower
  obtain ⟨b, hb⟩ := quotient_of_mod (Nat.le_of_lt above) (residue.trans hM)
  refine ⟨b, n, k+j+A, ?_, Nat.div_eq_of_lt_le ?_ ?_, hb ▸ orbit⟩
  · have hsum : (j+A) % D = w % D := by
      rw [Nat.add_mod, hj, hA, hw, Nat.zero_add, Nat.zero_mod]
    dsimp [n]
    rw [Nat.add_mod, Nat.sub_mod_eq_zero_of_mod_eq hsum, Nat.add_zero, Nat.mod_mod]
  · rw [hb] at lower
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left lower))
  · rw [hb] at upper
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left upper)

end SmallMachineRank.Basin
