import Std

/-!
# Affine lifting for the accelerated Collatz map

`step` combines an odd Collatz step with the forced division by two.  The
main theorem, `iterate_add_pow_mul`, says that the first `r` parity decisions
depend only on the input modulo `2^r`, and gives the exact affine action on
the remaining quotient.

Everything in this file uses Lean's core natural-number arithmetic and `Std`;
there are no admitted or unproved obligations.
-/

namespace CollatzDescent

/-- The accelerated Collatz map: divide even inputs by two, and map an odd
input `n` to `(3*n+1)/2`. -/
def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The slope contributed by one accelerated Collatz step. -/
def stepScale (n : Nat) : Nat :=
  if n % 2 = 0 then 1 else 3

/-- Iteration with the starting value first and the number of steps second. -/
def iterate (n : Nat) : Nat → Nat
  | 0 => n
  | r + 1 => iterate (step n) r

/-- The number of odd values encountered during the first `r` steps. -/
def oddCount (n : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => (if n % 2 = 0 then 0 else 1) + oddCount (step n) r

@[simp] theorem iterate_zero (n : Nat) : iterate n 0 = n := rfl

@[simp] theorem iterate_succ (n r : Nat) :
    iterate n (r + 1) = iterate (step n) r := rfl

@[simp] theorem oddCount_zero (n : Nat) : oddCount n 0 = 0 := rfl

@[simp] theorem oddCount_succ (n r : Nat) :
    oddCount n (r + 1) =
      (if n % 2 = 0 then 0 else 1) + oddCount (step n) r := rfl

theorem oddCount_le (n t : Nat) : oddCount n t ≤ t := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    rw [oddCount_succ]
    have tail := ih (step n)
    split <;> omega

/-- Adding an even displacement preserves the parity branch and changes one
accelerated Collatz step by slope `1` or `3`. -/
theorem step_add_two_mul (n m : Nat) :
    step (n + 2 * m) = step n + stepScale n * m := by
  unfold step stepScale
  rw [Nat.add_mul_mod_self_left]
  by_cases h : n % 2 = 0
  · simp only [h, if_pos]
    rw [Nat.add_mul_div_left (x := n) (z := m) (y := 2) (by decide)]
    simp
  · simp only [h]
    have hnum : 3 * (n + 2 * m) + 1 = (3 * n + 1) + 2 * (3 * m) := by
      omega
    rw [hnum, Nat.add_mul_div_left (x := 3 * n + 1) (z := 3 * m)
      (y := 2) (by decide)]
    simp

/-- The one-step slope is exactly `3` to the power of the one-step odd count. -/
theorem stepScale_eq_pow (n : Nat) :
    stepScale n = 3 ^ (if n % 2 = 0 then 0 else 1) := by
  unfold stepScale
  by_cases h : n % 2 = 0 <;> simp [h]

/-- Exact affine lifting through `r` accelerated Collatz steps.

Inputs in the same residue class modulo `2^r` follow the same first `r`
parity branches.  If the representative `a` encounters `s` odd values, the
quotient is consequently multiplied by `3^s`.
-/
theorem iterate_add_pow_mul (a q r : Nat) :
    iterate (a + 2 ^ r * q) r =
      iterate a r + 3 ^ (oddCount a r) * q := by
  induction r generalizing a q with
  | zero =>
      simp [iterate, oddCount]
  | succ r ih =>
      simp only [iterate, oddCount]
      have hoffset : a + 2 ^ (r + 1) * q = a + 2 * (2 ^ r * q) := by
        simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]
      rw [hoffset, step_add_two_mul]
      have hslope : stepScale a * (2 ^ r * q) = 2 ^ r * (stepScale a * q) := by
        ac_rfl
      rw [hslope, ih]
      by_cases h : a % 2 = 0
      · simp [h, stepScale]
      · simp only [h, if_false, stepScale]
        rw [Nat.pow_add]
        simp [Nat.mul_assoc, Nat.mul_comm]

/-- Affine lifts preserve the number of odd branches in their common prefix. -/
theorem oddCount_add_pow_mul (a q t : Nat) :
    oddCount (a+2^t*q) t = oddCount a t := by
  induction t generalizing a q with
  | zero => rfl
  | succ t ih =>
    have shift : a+2^(t+1)*q = a+2*(2^t*q) := by rw [Nat.pow_succ]; ac_rfl
    rw [shift, oddCount_succ, oddCount_succ a t, Nat.add_mul_mod_self_left,
      step_add_two_mul, Nat.mul_left_comm (stepScale a), ih]

/-- A shift by a multiple of `2^r` preserves each of the first `r` parities. -/
theorem prefix_parity_preserved (a q r t : Nat) (ht : t < r) :
    iterate (a + 2^r*q) t % 2 = iterate a t % 2 := by
  obtain ⟨d, eq⟩ : ∃ d, r = t+1+d := ⟨r-(t+1), by omega⟩
  have offset : a + 2^r*q = a + 2^t*(2*(2^d*q)) := by
    rw [eq, Nat.pow_add 2 (t+1) d, Nat.pow_succ]
    ac_rfl
  rw [offset, iterate_add_pow_mul, Nat.mul_left_comm (3^oddCount a t) 2,
    Nat.add_mul_mod_self_left]

/-- Each class splits at the next depth into two classes with opposite next
parities. Together with `prefix_parity_preserved`, this gives the bijection
between residue classes modulo `2^r` and length-`r` parity words. -/
theorem prefix_next_parity_flips (a r : Nat) :
    iterate (a + 2^r) r % 2 ≠ iterate a r % 2 := by
  have shift : iterate (a + 2^r) r = iterate a r + 3^oddCount a r := by
    simpa using iterate_add_pow_mul a 1 r
  have odd : (3:Nat)^oddCount a r % 2 = 1 := by
    rw [Nat.pow_mod]
    simp
  rw [shift]
  omega

/-- The first `k` parity decisions determine the low `k` input bits. -/
theorem parity_prefix_injective (x y k : Nat)
    (same : ∀ t < k, iterate x t % 2 = iterate y t % 2) :
    x % 2^k = y % 2^k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have low := ih (fun t ht => same t (Nat.lt_succ_of_lt ht))
    have lift (n : Nat) :
        iterate n k = iterate (n % 2^k) k +
          3^oddCount (n % 2^k) k * (n / 2^k) :=
      (congrArg (iterate · k) (Nat.mod_add_div n (2^k)).symm).trans
        (iterate_add_pow_mul _ _ _)
    have parity := same k (Nat.lt_succ_self k)
    rw [lift x, lift y, low] at parity
    have odd : (3:Nat)^oddCount (y % 2^k) k % 2 = 1 := by
      rw [Nat.pow_mod]
      simp
    have reduce (q : Nat) :
        (iterate (y % 2^k) k + 3^oddCount (y % 2^k) k*q)%2 =
          (iterate (y % 2^k) k % 2 + q%2)%2 := by
      rw [Nat.add_mod, Nat.mul_mod, odd, Nat.one_mul, Nat.mod_mod]
    rw [reduce, reduce] at parity
    have high : (x / 2^k)%2 = (y / 2^k)%2 := by omega
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, low, high]

/-- Each finite binary parity word is realized by a residue. The
construction extends the residue by at most one high input bit. -/
theorem parity_prefix_realized (word : Nat → Nat) (bits : ∀ t, word t < 2) (k : Nat) :
    ∃ a < 2^k, ∀ t < k, iterate a t % 2 = word t := by
  induction k with
  | zero => exact ⟨0, by decide, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨a, fits, earlier⟩ := ih
    by_cases next : iterate a k % 2 = word k
    · refine ⟨a, ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · intro t ht
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with early | rfl
        · exact earlier t early
        · exact next
    · refine ⟨a+2^k, ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · intro t ht
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with early | eq
        · have kept := prefix_parity_preserved a 1 k t early
          simpa using kept.trans (earlier t early)
        · rw [eq]
          have flips := prefix_next_parity_flips a k
          have bit := bits k
          omega

/-- Adding a bit at position `width` gives an exact iterate formula for all
times up to `width`, before the extra bit can change a parity decision. -/
theorem iterate_high_bit (a width t : Nat) (ht : t ≤ width) :
    iterate (a + 2 ^ width) t =
      iterate a t + 3 ^ (oddCount a t) * 2 ^ (width-t) := by
  have offset : (2 : Nat) ^ width = 2 ^ t * 2 ^ (width-t) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le ht]
  conv => lhs; rw [offset]
  exact iterate_add_pow_mul a (2 ^ (width-t)) t

/-- The slope from the odd steps is a lower bound before accounting for
the positive additive terms in the shortcut step. -/
theorem scaled_input_le_iterate (n t : Nat) :
    3 ^ (oddCount n t) * n ≤ 2 ^ t * iterate n t := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    have single : stepScale n * n ≤ 2 * step n := by
      by_cases even : n % 2 = 0 <;> simp [stepScale, step, even] <;> omega
    calc
      3 ^ (oddCount n (t+1)) * n =
          3 ^ (oddCount (step n) t) * (stepScale n * n) := by
        rw [stepScale_eq_pow, oddCount_succ,
          Nat.pow_add 3 (if n % 2 = 0 then 0 else 1) (oddCount (step n) t)]
        ac_rfl
      _ ≤ 3 ^ (oddCount (step n) t) * (2 * step n) :=
        Nat.mul_le_mul_left _ single
      _ = 2 * (3 ^ (oddCount (step n) t) * step n) := by ac_rfl
      _ ≤ 2 * (2 ^ t * iterate (step n) t) := Nat.mul_le_mul_left 2 (ih (step n))
      _ = 2 ^ (t+1) * iterate n (t+1) := by rw [Nat.pow_succ, iterate_succ]; ac_rfl

/-- A strict contraction by a positive integer factor at time `t`
transfers to every nonnegative lift by a multiple of `2^t`. -/
theorem contraction_lifts (a t factor : Nat)
    (contract : factor * iterate a t < a) :
    ∀ q, factor * iterate (a + 2 ^ t * q) t < a + 2 ^ t * q := by
  have weak : (factor * 3 ^ (oddCount a t)) * a ≤ 2 ^ t * (factor * iterate a t) := by
    calc
      _ = factor * (3 ^ (oddCount a t) * a) := by ac_rfl
      _ ≤ factor * (2 ^ t * iterate a t) :=
        Nat.mul_le_mul_left factor (scaled_input_le_iterate a t)
      _ = _ := by ac_rfl
  have less := Nat.mul_lt_mul_of_pos_left contract (Nat.pow_pos (n := t) (show 0 < 2 by decide))
  have slope : factor * 3 ^ (oddCount a t) < 2 ^ t :=
    Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt weak less)
  intro q
  rw [iterate_add_pow_mul, Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right contract _)
    (Nat.add_le_add_left (Nat.mul_le_mul_right q (Nat.le_of_lt slope)) a)

/-- Any strict numerical descent proved within the original width
still holds at that time after adding the high bit. -/
theorem strict_descent_add_high_bit (a width t : Nat) (ht : t ≤ width)
    (desc : iterate a t < a) : iterate (a + 2 ^ width) t < a + 2 ^ width := by
  have offset : (2 : Nat) ^ width = 2 ^ t * 2 ^ (width-t) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le ht]
  rw [offset]
  simpa using contraction_lifts a t 1 (by simpa using desc) (2 ^ (width-t))

/-- A drop proved within a low-bit truncation transfers to its
original input. A fixed input without a drop therefore survives every
width, and the converse follows once the entire input fits. -/
theorem truncations_survive_iff (n : Nat) :
    (∀ k t, t ≤ k → n%2^k ≤ iterate (n%2^k) t) ↔ ∀ t, n ≤ iterate n t := by
  constructor
  · intro survives t
    have fits : n < 2^(n+t) :=
      Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
    have h := survives (n+t) t (by omega)
    rwa [Nat.mod_eq_of_lt fits] at h
  · intro survives k t early
    by_cases drop : iterate (n%2^k) t < n%2^k
    · have split : n = n%2^k + 2^t*(2^(k-t)*(n/2^k)) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le early]
        exact (Nat.mod_add_div n (2^k)).symm
      have lift := contraction_lifts (n%2^k) t 1 (by simpa using drop) (2^(k-t)*(n/2^k))
      rw [← split, Nat.one_mul] at lift
      exact (Nat.not_lt_of_ge (survives t) lift).elim
    · omega

/-- A certificate of more than a factor-two decrease transfers a full
bit-length drop to the next width. -/
theorem bucket_drop_add_high_bit (a width t : Nat) (ht : t ≤ width)
    (fits : a < 2 ^ width) (half : 2 * iterate a t < a) :
    iterate (a + 2 ^ width) t < 2 ^ width := by
  have offset : (2 : Nat) ^ width = 2 ^ t * 2 ^ (width-t) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le ht]
  have lift := contraction_lifts a t 2 half (2 ^ (width-t))
  rw [← offset] at lift
  omega

/-- Four-bit 9 and its five-bit lift 25 both descend numerically in two steps.
Only the first crosses its bit-bucket boundary by then. -/
theorem high_bit_lift_can_delay_bucket_drop :
    iterate 9 2 = 7 ∧ iterate 25 2 = 19 ∧
      iterate 9 2 < 8 ∧ 16 ≤ iterate 25 2 ∧ iterate 25 2 < 25 := by
  decide

/-- A residue representative that descends, with no more odd-step expansion
than the available power of two, certifies strict descent for its entire
`2^r` residue class. -/
theorem descent_of_certificate (a r : Nat)
    (hdesc : iterate a r < a)
    (hscale : 3 ^ (oddCount a r) ≤ 2 ^ r) :
    ∀ q, iterate (a + 2 ^ r * q) r < a + 2 ^ r * q := by
  intro q
  rw [iterate_add_pow_mul]
  have h₁ : iterate a r + 3 ^ (oddCount a r) * q <
      a + 3 ^ (oddCount a r) * q := Nat.add_lt_add_right hdesc _
  have h₂ : a + 3 ^ (oddCount a r) * q ≤ a + 2 ^ r * q := by
    exact Nat.add_le_add_left (Nat.mul_le_mul_right q hscale) a
  exact Nat.lt_of_lt_of_le h₁ h₂

/-- On a fixed residue class, the affine lifting formula is monotone in the
quotient.  It therefore suffices to check the largest class member in a
bounded interval against a desired cutoff. -/
theorem below_cutoff_of_class_max (a r qMax cutoff : Nat)
    (hmax : iterate (a + 2 ^ r * qMax) r < cutoff) :
    ∀ q, q ≤ qMax → iterate (a + 2 ^ r * q) r < cutoff := by
  intro q hq
  rw [iterate_add_pow_mul] at hmax ⊢
  have hmul : 3 ^ (oddCount a r) * q ≤
      3 ^ (oddCount a r) * qMax :=
    Nat.mul_le_mul_left _ hq
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hmul _) hmax

/-- Every even residue class descends after one accelerated step. -/
theorem even_class_descends (a : Nat) (ha : 0 < a) :
    ∀ q, iterate (2 * a + 2 * q) 1 < 2 * a + 2 * q := by
  apply descent_of_certificate (a := 2 * a) (r := 1)
  · simp [iterate, step, ha]
  · simp [oddCount]

/-- A nontrivial concrete certificate: every number congruent to `3` modulo
`32` is smaller after five accelerated Collatz steps. -/
theorem class_three_mod_32_descends :
    ∀ q, iterate (3 + 32 * q) 5 < 3 + 32 * q := by
  simpa using descent_of_certificate (a := 3) (r := 5) (by decide) (by decide)

/-- Every number congruent to `7` modulo `128` is smaller after seven
accelerated Collatz steps. -/
theorem class_seven_mod_128_descends :
    ∀ q, iterate (7 + 128 * q) 7 < 7 + 128 * q := by
  simpa using descent_of_certificate (a := 7) (r := 7) (by decide) (by decide)

/-- A bounded, multi-start example.  The four values `3 + 32*q` for
`4 ≤ q ≤ 7` are exactly the members of this residue class in the eight-bit
bucket. Every one increases on its first step, then all are below the bucket's
lower boundary after five steps. -/
theorem class_three_eight_bit_bucket_grows_then_drops :
    ∀ q, 4 ≤ q → q ≤ 7 →
      128 ≤ 3 + 32 * q ∧ 3 + 32 * q < 256 ∧
      3 + 32 * q < iterate (3 + 32 * q) 1 ∧
      iterate (3 + 32 * q) 5 < 128 := by
  intro q hlow hhigh
  have hdrop : iterate (3 + 32 * q) 5 < 128 := by
    have hmax : iterate (3 + 2 ^ 5 * 7) 5 < 128 := by decide
    simpa using below_cutoff_of_class_max (a := 3) (r := 5)
      (qMax := 7) (cutoff := 128) hmax q hhigh
  have hoffset : 3 + 32 * q = 3 + 2 * (16 * q) := by omega
  have hgrow : 3 + 32 * q < iterate (3 + 32 * q) 1 := by
    rw [hoffset, iterate_succ, step_add_two_mul]
    simp [iterate, step, stepScale]
    omega
  exact ⟨by omega, by omega, hgrow, hdrop⟩

end CollatzDescent
