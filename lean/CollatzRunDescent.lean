import CollatzDescent

/-!
# Long odd runs followed by power-of-two descent

This file isolates a simple family whose accelerated Collatz behavior is
symbolic at every width. Starting from `2^r*q - 1`, the first `r` inputs are
odd and the exact iterate is `3^r*q - 1`. Any known power of two dividing
that result then gives an equally exact run of even steps.
-/

namespace CollatzRunDescent

open CollatzDescent

/-- An even accelerated Collatz step removes its factor of two. -/
@[simp] theorem step_two_mul (m : Nat) : step (2 * m) = m := by
  simp [step]

/-- An odd accelerated Collatz step in quotient form. -/
@[simp] theorem step_one_add_two_mul (m : Nat) :
    step (1 + 2 * m) = 3 * m + 2 := by
  have h := step_add_two_mul 1 m
  simpa [step, stepScale, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

/-- Iterating for `r+e` steps is iteration for `r` and then for `e`. -/
theorem iterate_add_steps (n r e : Nat) :
    iterate n (r + e) = iterate (iterate n r) e := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
      calc
        iterate n (Nat.succ r + e) = iterate (step n) (r + e) := by
          rw [Nat.succ_add]
          rfl
        _ = iterate (iterate (step n) r) e := ih (step n)
        _ = iterate (iterate n (Nat.succ r)) e := by rfl

/-- The odd counts of consecutive words add. -/
theorem oddCount_add_steps (n u t : Nat) :
    oddCount n (u+t) = oddCount n u+oddCount (iterate n u) t := by
  induction u generalizing n with
  | zero => simp
  | succ u ih =>
    rw [show u+1+t = (u+t)+1 by omega, oddCount_succ, ih,
      oddCount_succ n u, iterate_succ]
    omega

/-- A number with `e` explicit factors of two reaches its quotient after
exactly `e` accelerated Collatz steps. -/
theorem iterate_two_pow_mul (d e : Nat) :
    iterate (2 ^ e * d) e = d := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [iterate_succ]
      have hfactor : 2 ^ (e + 1) * d = 2 * (2 ^ e * d) := by
        rw [Nat.pow_succ]
        ac_rfl
      rw [hfactor, step_two_mul, ih]

/-- Every prefix of a known even run removes exactly that many factors of
two. -/
theorem iterate_two_pow_mul_prefix (d e j : Nat) (hj : j ≤ e) :
    iterate (2 ^ e * d) j = 2 ^ (e - j) * d := by
  have hfactor : 2 ^ e * d = 2 ^ j * (2 ^ (e - j) * d) := by
    calc
      2 ^ e * d = 2 ^ (j + (e - j)) * d := by
        rw [Nat.add_sub_of_le hj]
      _ = (2 ^ j * 2 ^ (e - j)) * d := by rw [Nat.pow_add]
      _ = 2 ^ j * (2 ^ (e - j) * d) := by ac_rfl
  rw [hfactor, iterate_two_pow_mul]

/-- Exact value after the all-odd prefix beginning at `2^r*q - 1`. -/
theorem iterate_two_pow_mul_sub_one (q r : Nat) (hq : 0 < q) :
    iterate (2 ^ r * q - 1) r = 3 ^ r * q - 1 := by
  induction r generalizing q with
  | zero => simp
  | succ r ih =>
      have hpos : 0 < 2 ^ r * q :=
        Nat.mul_pos (Nat.pow_pos (by decide)) hq
      have hinput : 2 ^ (r + 1) * q - 1 =
          1 + 2 * (2 ^ r * q - 1) := by
        have hp : 2 ^ (r + 1) * q = 2 * (2 ^ r * q) := by
          rw [Nat.pow_succ]
          ac_rfl
        rw [hp]
        omega
      have hstep₁ : 3 * (2 ^ r * q - 1) + 2 =
          3 * (2 ^ r * q) - 1 := by
        omega
      have hstep₂ : 3 * (2 ^ r * q) = 2 ^ r * (3 * q) := by
        ac_rfl
      rw [hinput, iterate_succ, step_one_add_two_mul, hstep₁, hstep₂,
        ih (3 * q) (Nat.mul_pos (by decide) hq)]
      rw [Nat.pow_succ]
      congr 1
      ac_rfl

/-- The all-odd prefix really encounters exactly `r` odd values. -/
theorem oddCount_two_pow_mul_sub_one (q r : Nat) (hq : 0 < q) :
    oddCount (2 ^ r * q - 1) r = r := by
  induction r generalizing q with
  | zero => simp
  | succ r ih =>
      have hpos : 0 < 2 ^ r * q :=
        Nat.mul_pos (Nat.pow_pos (by decide)) hq
      have hinput : 2 ^ (r + 1) * q - 1 =
          1 + 2 * (2 ^ r * q - 1) := by
        have hp : 2 ^ (r + 1) * q = 2 * (2 ^ r * q) := by
          rw [Nat.pow_succ]
          ac_rfl
        rw [hp]
        omega
      have hstep₁ : 3 * (2 ^ r * q - 1) + 2 =
          3 * (2 ^ r * q) - 1 := by
        omega
      have hstep₂ : 3 * (2 ^ r * q) = 2 ^ r * (3 * q) := by
        ac_rfl
      rw [hinput, oddCount_succ]
      have hodd : (1 + 2 * (2 ^ r * q - 1)) % 2 ≠ 0 := by
        rw [Nat.add_mul_mod_self_left]
        decide
      rw [if_neg hodd, step_one_add_two_mul, hstep₁, hstep₂,
        ih (3 * q) (Nat.mul_pos (by decide) hq)]
      omega

/-- Exact odd-run/even-run evaluation from an explicit factorization. -/
theorem iterate_odd_then_even_of_factor (q r e d : Nat) (hq : 0 < q)
    (hfactor : 3 ^ r * q - 1 = 2 ^ e * d) :
    iterate (2 ^ r * q - 1) (r + e) = d := by
  rw [iterate_add_steps, iterate_two_pow_mul_sub_one q r hq, hfactor,
    iterate_two_pow_mul]

/-- Divisibility by `2^e` makes the value after the odd and even runs the
corresponding quotient. -/
theorem iterate_odd_then_even_of_dvd (q r e : Nat) (hq : 0 < q)
    (hdiv : 2 ^ e ∣ 3 ^ r * q - 1) :
    iterate (2 ^ r * q - 1) (r + e) =
      (3 ^ r * q - 1) / 2 ^ e := by
  obtain ⟨d, hd⟩ := hdiv
  rw [iterate_odd_then_even_of_factor q r e d hq hd, hd]
  exact (Nat.mul_div_right d (Nat.pow_pos (by decide))).symm

/-- The scale condition `3^r ≤ 2^(r+e-1)` forces the odd/even run to end
strictly below half of the original `2^r*q` scale. -/
theorem quotient_lt_half_scale (q r e d : Nat)
    (hq : 0 < q) (hr : 0 < r)
    (hfactor : 3 ^ r * q - 1 = 2 ^ e * d)
    (hscale : 3 ^ r ≤ 2 ^ (r + e - 1)) :
    d < 2 ^ (r - 1) * q := by
  have hthreePos : 0 < 3 ^ r * q :=
    Nat.mul_pos (Nat.pow_pos (by decide)) hq
  have hminus : 3 ^ r * q - 1 < 3 ^ r * q := by omega
  have hscaled : 3 ^ r * q ≤ 2 ^ (r + e - 1) * q :=
    Nat.mul_le_mul_right q hscale
  have hlt : 2 ^ e * d < 2 ^ (r + e - 1) * q := by
    rw [← hfactor]
    exact Nat.lt_of_lt_of_le hminus hscaled
  have hexp : r + e - 1 = e + (r - 1) := by omega
  have hrhs : 2 ^ (r + e - 1) * q =
      2 ^ e * (2 ^ (r - 1) * q) := by
    rw [hexp, Nat.pow_add]
    ac_rfl
  rw [hrhs] at hlt
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- A complete bucket-drop certificate for the long-odd family. If the
starting value lies in the `k`-bit bucket, the stated scale bound ensures the
value after the odd run and the known even run lies below that bucket. -/
theorem bucket_drop_of_factor (q r e d k : Nat)
    (hq : 0 < q) (hr : 0 < r) (hk : 0 < k)
    (hfactor : 3 ^ r * q - 1 = 2 ^ e * d)
    (hscale : 3 ^ r ≤ 2 ^ (r + e - 1))
    (_hlower : 2 ^ (k - 1) ≤ 2 ^ r * q - 1)
    (hupper : 2 ^ r * q - 1 < 2 ^ k) :
    iterate (2 ^ r * q - 1) (r + e) < 2 ^ (k - 1) := by
  have hdlt : d < 2 ^ (r - 1) * q :=
    quotient_lt_half_scale q r e d hq hr hfactor hscale
  have hprodPos : 0 < 2 ^ r * q :=
    Nat.mul_pos (Nat.pow_pos (by decide)) hq
  have hprodLe : 2 ^ r * q ≤ 2 ^ k := by omega
  have hrpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    calc
      2 ^ r = 2 ^ ((r - 1) + 1) := by congr 1 <;> omega
      _ = 2 ^ (r - 1) * 2 := by rw [Nat.pow_succ]
      _ = 2 * 2 ^ (r - 1) := by ac_rfl
  have hkpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    calc
      2 ^ k = 2 ^ ((k - 1) + 1) := by congr 1 <;> omega
      _ = 2 ^ (k - 1) * 2 := by rw [Nat.pow_succ]
      _ = 2 * 2 ^ (k - 1) := by ac_rfl
  have hhalfLe : 2 ^ (r - 1) * q ≤ 2 ^ (k - 1) := by
    have htwice : 2 * (2 ^ (r - 1) * q) ≤ 2 * 2 ^ (k - 1) := by
      simpa [hrpow, hkpow, Nat.mul_assoc] using hprodLe
    exact Nat.le_of_mul_le_mul_left htwice (by decide)
  rw [iterate_odd_then_even_of_factor q r e d hq hfactor]
  exact Nat.lt_of_lt_of_le hdlt hhalfLe

/-- Divisibility-form corollary of `bucket_drop_of_factor`. -/
theorem bucket_drop_of_dvd (q r e k : Nat)
    (hq : 0 < q) (hr : 0 < r) (hk : 0 < k)
    (hdiv : 2 ^ e ∣ 3 ^ r * q - 1)
    (hscale : 3 ^ r ≤ 2 ^ (r + e - 1))
    (hlower : 2 ^ (k - 1) ≤ 2 ^ r * q - 1)
    (hupper : 2 ^ r * q - 1 < 2 ^ k) :
    iterate (2 ^ r * q - 1) (r + e) < 2 ^ (k - 1) := by
  obtain ⟨d, hd⟩ := hdiv
  exact bucket_drop_of_factor q r e d k hq hr hk hd hscale hlower hupper

/-- The five-bit value `23 = 2^3*3-1` follows three odd steps to `80`, then
four even steps to `5`, crossing below the five-bit bucket. -/
theorem twenty_three_exact_run : iterate 23 7 = 5 := by
  simpa using iterate_odd_then_even_of_factor 3 3 4 5 (by decide) (by decide)

theorem twenty_three_bucket_drop : iterate 23 7 < 16 := by
  simpa using bucket_drop_of_factor 3 3 4 5 5
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

end CollatzRunDescent
