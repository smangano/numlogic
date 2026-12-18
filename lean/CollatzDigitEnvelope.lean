import CollatzRunDescent

/-!
# A sharp digit envelope for accelerated Collatz iterates

The exact affine lift across a binary digit has slope `3^s`, where `s` is
the number of odd branches.  Structural induction on the leading digit
shows that the residue-class intercept is always smaller than one copy of
that slope.  The resulting bounds are finite iterate statements and make
no global convergence claim.
-/

namespace CollatzDigitEnvelope

open CollatzDescent CollatzRunDescent

/-- If a value is below twice an odd scale `3^s`, its next shifted value
is below the scale selected by its next parity branch. -/
private theorem step_below_twice_scale (x s : Nat)
    (hx : x < 2 * 3 ^ s) :
    step x + 1 ≤
      3 ^ (s + (if x % 2 = 0 then 0 else 1)) := by
  by_cases even : x % 2 = 0
  · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero even
    rw [step_two_mul]
    simp only [Nat.mul_mod_right, if_pos, Nat.add_zero]
    omega
  · have hmod : x % 2 = 1 := by
      have hlt := Nat.mod_lt x (by decide : 0 < 2)
      omega
    have hform : x = 1 + 2 * (x / 2) := by
      have hdivision := Nat.mod_add_div x 2
      omega
    rw [hform] at hx
    rw [hform, step_one_add_two_mul]
    simp [Nat.pow_succ]
    omega

/-- Append one branch after a prefix whose endpoint is below twice its
odd-step scale. -/
private theorem extend_digit_envelope (n k : Nat)
    (hprefix : iterate n k < 2 * 3 ^ (oddCount n k)) :
    iterate n (k + 1) + 1 ≤ 3 ^ (oddCount n (k + 1)) := by
  have hstep := step_below_twice_scale (iterate n k) (oddCount n k) hprefix
  have hiter : iterate n (k + 1) = step (iterate n k) := by
    rw [iterate_add_steps n k 1]
    rfl
  have hcount : oddCount n (k + 1) =
      oddCount n k +
        (if iterate n k % 2 = 0 then 0 else 1) := by
    rw [oddCount_add_steps n k 1]
    rfl
  rw [hiter, hcount]
  exact hstep

/-- Sharp fundamental-digit envelope.  An input below `2^k`, after `k`
shortcut steps, has endpoint plus one at most its affine slope `3^s`. -/
theorem digit_envelope (a k : Nat) (ha : a < 2 ^ k) :
    iterate a k + 1 ≤ 3 ^ (oddCount a k) := by
  induction k generalizing a with
  | zero =>
      have ha0 : a = 0 := by simpa using ha
      subst a
      simp
  | succ k ih =>
      by_cases low : a < 2 ^ k
      · have hlow := ih a low
        have hscalePos : 0 < 3 ^ (oddCount a k) := Nat.pow_pos (by decide)
        apply extend_digit_envelope a k
        omega
      · have hlower : 2 ^ k ≤ a := by omega
        let b := a - 2 ^ k
        have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
        have hb : b < 2 ^ k := by
          dsimp [b]
          rw [hpow] at ha
          omega
        have haEq : a = b + 2 ^ k := by
          dsimp [b]
          omega
        have hbase := ih b hb
        have hbaseLt : iterate b k < 3 ^ (oddCount b k) := by omega
        have hiter : iterate a k =
            iterate b k + 3 ^ (oddCount b k) := by
          rw [haEq]
          simpa using iterate_add_pow_mul b 1 k
        have hcount : oddCount a k = oddCount b k := by
          rw [haEq]
          simpa using oddCount_add_pow_mul b 1 k
        apply extend_digit_envelope a k
        rw [hiter, hcount]
        omega

/-- Quotient-form envelope on every affine lift of a fundamental residue. -/
theorem quotient_envelope (a q k : Nat) (ha : a < 2 ^ k) :
    iterate (a + 2 ^ k * q) k + 1 ≤
      3 ^ (oddCount a k) * (q + 1) := by
  rw [iterate_add_pow_mul, Nat.mul_add, Nat.mul_one]
  have hbase := digit_envelope a k ha
  omega

/-- Global form: after `k` steps, the endpoint is bounded by the odd slope
times one more than the input's coarse quotient by `2^k`. -/
theorem global_quotient_envelope (n k : Nat) :
    iterate n k + 1 ≤
      3 ^ (oddCount n k) * (n / 2 ^ k + 1) := by
  let a := n % 2 ^ k
  let q := n / 2 ^ k
  have hpowPos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have ha : a < 2 ^ k := by
    dsimp [a]
    exact Nat.mod_lt n hpowPos
  have hnEq : n = a + 2 ^ k * q := by
    dsimp [a, q]
    exact (Nat.mod_add_div n (2 ^ k)).symm
  have hcount : oddCount n k = oddCount a k := by
    rw [hnEq]
    exact oddCount_add_pow_mul a q k
  have h := quotient_envelope a q k ha
  rw [← hnEq] at h
  rw [hcount]
  exact h

private theorem oddCount_two_pow_mul (d e : Nat) :
    oddCount (2 ^ e * d) e = 0 := by
  induction e with
  | zero => simp
  | succ e ih =>
      have hfactor : 2 ^ (e + 1) * d = 2 * (2 ^ e * d) := by
        rw [Nat.pow_succ]
        ac_rfl
      rw [hfactor, oddCount_succ]
      simp only [Nat.mul_mod_right, if_pos, step_two_mul, Nat.zero_add]
      exact ih

/-- The envelope is attained for every feasible odd count and every coarse
quotient.  The witness has `k-s` initial even branches followed by `s` odd
branches. -/
theorem quotient_envelope_sharp (k s q : Nat) (hs : s ≤ k) :
    let a := 2 ^ (k - s) * (2 ^ s - 1)
    a < 2 ^ k ∧
      oddCount (a + 2 ^ k * q) k = s ∧
      iterate (a + 2 ^ k * q) k + 1 = 3 ^ s * (q + 1) := by
  dsimp only
  let a := 2 ^ (k - s) * (2 ^ s - 1)
  have htwoPos : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hminus : 2 ^ s - 1 < 2 ^ s := by omega
  have ha : a < 2 ^ k := by
    dsimp [a]
    have hmul := Nat.mul_lt_mul_of_pos_left hminus
      (Nat.pow_pos (n := k - s) (show 0 < (2 : Nat) by decide))
    have hpow : 2 ^ (k - s) * 2 ^ s = 2 ^ k := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hs]
    rw [hpow] at hmul
    exact hmul
  have hkSplit : k = (k - s) + s := (Nat.sub_add_cancel hs).symm
  have hevenIter : iterate a (k - s) = 2 ^ s - 1 := by
    dsimp [a]
    exact iterate_two_pow_mul (2 ^ s - 1) (k - s)
  have hevenCount : oddCount a (k - s) = 0 := by
    dsimp [a]
    exact oddCount_two_pow_mul (2 ^ s - 1) (k - s)
  have hoddIter : iterate (2 ^ s - 1) s = 3 ^ s - 1 := by
    simpa using iterate_two_pow_mul_sub_one 1 s (by decide)
  have hoddCount : oddCount (2 ^ s - 1) s = s := by
    simpa using oddCount_two_pow_mul_sub_one 1 s (by decide)
  have hbaseIter : iterate a k = 3 ^ s - 1 := by
    calc
      iterate a k = iterate a ((k - s) + s) := by rw [← hkSplit]
      _ = iterate (iterate a (k - s)) s := iterate_add_steps a (k - s) s
      _ = iterate (2 ^ s - 1) s := by rw [hevenIter]
      _ = 3 ^ s - 1 := hoddIter
  have hbaseCount : oddCount a k = s := by
    calc
      oddCount a k = oddCount a ((k - s) + s) := by rw [← hkSplit]
      _ = oddCount a (k - s) + oddCount (iterate a (k - s)) s :=
        oddCount_add_steps a (k - s) s
      _ = 0 + oddCount (2 ^ s - 1) s := by rw [hevenCount, hevenIter]
      _ = s := by rw [hoddCount, Nat.zero_add]
  have hliftCount : oddCount (a + 2 ^ k * q) k = s := by
    rw [oddCount_add_pow_mul, hbaseCount]
  have hliftIter : iterate (a + 2 ^ k * q) k =
      3 ^ s - 1 + 3 ^ s * q := by
    rw [iterate_add_pow_mul, hbaseIter, hbaseCount]
  refine ⟨ha, hliftCount, ?_⟩
  rw [hliftIter, Nat.mul_add, Nat.mul_one]
  have hthreePos : 0 < 3 ^ s := Nat.pow_pos (by decide)
  have hone : 1 ≤ 3 ^ s := by omega
  have hcancel : 3 ^ s - 1 + 1 = 3 ^ s := Nat.sub_add_cancel hone
  calc
    3 ^ s - 1 + 3 ^ s * q + 1 =
        (3 ^ s - 1 + 1) + 3 ^ s * q := by omega
    _ = 3 ^ s + 3 ^ s * q := by rw [hcancel]
    _ = 3 ^ s * q + 3 ^ s := by omega

/-- At a fixed odd count, the whole next-width bucket drops below its
lower edge in `k` steps exactly when the sharp bound allows it. -/
theorem next_bucket_threshold (k s : Nat) (hs : s ≤ k) :
    (∀ a < 2^k, oddCount (a+2^k) k = s → iterate (a+2^k) k < 2^k) ↔
      2*3^s ≤ 2^k := by
  constructor
  · intro drops
    obtain ⟨ha, count, attains⟩ := quotient_envelope_sharp k s 1 hs
    simp only [Nat.mul_one] at count attains
    have drop := drops _ ha count
    rw [Nat.mul_comm (3^s)] at attains
    omega
  · intro bound a ha count
    have countLift := oddCount_add_pow_mul a 1 k
    rw [Nat.mul_one, count] at countLift
    have upper := quotient_envelope a 1 k ha
    rw [Nat.mul_one, ← countLift, Nat.mul_comm (3^s)] at upper
    omega

/-- Sharp cutoff for all high-word extensions of a given width and
odd-step count. The lower word may be any representative having that
count. -/
theorem extension_cutoff_threshold (n k s cutoff : Nat) (hs : s ≤ n) :
    (∀ a < 2^n, ∀ q < 2^k, oddCount (a+2^n*q) n = s →
      iterate (a+2^n*q) n < cutoff) ↔ 3^s*2^k ≤ cutoff := by
  constructor
  · intro drops
    let q := 2^k-1
    have positive : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
    have fits : q < 2^k := by dsimp [q]; omega
    have endWord : q+1 = 2^k := by dsimp [q]; omega
    obtain ⟨lowFits, count, sharp⟩ := quotient_envelope_sharp n s q hs
    have drop := drops _ lowFits q fits count
    rw [endWord] at sharp
    omega
  · intro threshold a lowFits q highFits count
    have upper := quotient_envelope a q n lowFits
    rw [← oddCount_add_pow_mul a q n, count] at upper
    have last := Nat.mul_le_mul_left (3^s) (show q+1 ≤ 2^k by omega)
    omega

/-- A one in the new leading position puts the normalized endpoint
at or above one half, regardless of the parity word. -/
theorem high_bit_normalized_endpoint (a k : Nat) (high : 2^k ≤ a) :
    3^oddCount a (k+1) ≤ 2*iterate a (k+1) := by
  have scaled := scaled_input_le_iterate a (k+1)
  have low := Nat.mul_le_mul_left (3^oddCount a (k+1)) high
  apply Nat.le_of_mul_le_mul_left (c := 2^k) _ (Nat.pow_pos (by decide : 0 < 2))
  calc
    _ = 3^oddCount a (k+1)*2^k := Nat.mul_comm _ _
    _ ≤ 3^oddCount a (k+1)*a := low
    _ ≤ 2^(k+1)*iterate a (k+1) := scaled
    _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]

private theorem two_steps_normalized_bound (n : Nat) :
    2*iterate n 2 < 3^oddCount n 2*(n+1) := by
  by_cases large : 4 ≤ n
  · have upper : iterate n 2+1 ≤ 3^oddCount n 2*(n/4+1) := global_quotient_envelope n 2
    have quotient : 2*(n/4+1) ≤ n+1 := by omega
    calc
      _ < 2*(iterate n 2+1) := by omega
      _ ≤ 2*(3^oddCount n 2*(n/4+1)) := Nat.mul_le_mul_left _ upper
      _ = 3^oddCount n 2*(2*(n/4+1)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ quotient
  · have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> decide

/-- Two zero bits of padding take the normalized endpoint below one
half. The denominator is the odd-step slope at the new width. -/
theorem two_zero_bits_normalized_endpoint (a k : Nat) (fits : a < 2^k) :
    2*iterate a (k+2) < 3^oddCount a (k+2) := by
  rw [iterate_add_steps, oddCount_add_steps, Nat.pow_add]
  calc
    _ < 3^oddCount (iterate a k) 2*(iterate a k+1) := two_steps_normalized_bound _
    _ ≤ 3^oddCount (iterate a k) 2*3^oddCount a k :=
      Nat.mul_le_mul_left _ (digit_envelope a k fits)
    _ = _ := Nat.mul_comm _ _

/-- A compatible family is given by its low input words at every
width. Stabilizing means that its input bits eventually become zero. -/
theorem eventual_zero_padding_iff_small_normalized_endpoint (a : Nat → Nat)
    (fits : ∀ k, a k < 2^k)
    (extend : ∀ k, a (k+1) = a k ∨ a (k+1) = a k+2^k) :
    (∃ N, ∀ k ≥ N, a k = a N) ↔
      (∃ N, ∀ k ≥ N, 2*iterate (a k) k < 3^oddCount (a k) k) := by
  constructor
  · rintro ⟨N, stable⟩
    refine ⟨N+2, fun k hk => ?_⟩
    have old : N ≤ k-2 := by omega
    have same : a k = a (k-2) := (stable k (by omega)).trans (stable _ old).symm
    have bound := two_zero_bits_normalized_endpoint (a (k-2)) (k-2) (fits _)
    rw [show k-2+2=k by omega, ← same] at bound
    exact bound
  · rintro ⟨N, small⟩
    have still (k : Nat) (hk : N ≤ k) : a (k+1) = a k := by
      rcases extend k with same | one
      · exact same
      · have high : 2^k ≤ a (k+1) := by omega
        exact (Nat.not_lt_of_ge (high_bit_normalized_endpoint _ _ high)
          (small (k+1) (by omega))).elim
    refine ⟨N, fun k hk => ?_⟩
    have stable (d : Nat) : a (N+d) = a N := by
      induction d with
      | zero => rfl
      | succ d ih => exact (still (N+d) (by omega)).trans ih
    simpa only [Nat.add_sub_of_le hk] using stable (k-N)

/-- When two orbit states fit a common width, agreement on that many
parity bits certifies equality of the states. -/
theorem parity_repetition_closes_within_width (x p k : Nat) (first : x < 2^k)
    (second : iterate x p < 2^k)
    (repeats : ∀ t < k, iterate x (p+t) % 2 = iterate x t % 2) :
    iterate x p = x := by
  have congruence := parity_prefix_injective (iterate x p) x k
    (fun t ht => by rw [← iterate_add_steps]; exact repeats t ht)
  rwa [Nat.mod_eq_of_lt first, Nat.mod_eq_of_lt second] at congruence

/-- Three consecutive copies of a parity block force a return if
the block length is at least the input width. -/
theorem parity_cube_forces_return (x p : Nat) (fits : x < 2^p)
    (repeats : ∀ t < p+p, iterate x (p+t) % 2 = iterate x t % 2) :
    iterate x p = x := by
  have powers : 2^(p+p) = 4^p := by
    rw [← Nat.two_mul, Nat.pow_mul]
  have first : x < 2^(p+p) :=
    Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) (by omega))
  have second : iterate x p < 2^(p+p) := by
    have upper := digit_envelope x p fits
    rw [powers]
    exact Nat.lt_of_lt_of_le (by omega : iterate x p < 3^oddCount x p)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (oddCount_le x p))
        (Nat.pow_le_pow_left (by decide) p))
  exact parity_repetition_closes_within_width x p (p+p) first second repeats

end CollatzDigitEnvelope
