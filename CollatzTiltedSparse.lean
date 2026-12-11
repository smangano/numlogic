import CollatzTiltedChecks

/-!
# Pointwise return when the low bits of the parameter are sparse

The finite Boolean certificate is checked by the Lean kernel in
`CollatzTiltedChecks`. This file proves that the modular computation
certifies the original trajectories and that its pruning is exhaustive.
-/

namespace CollatzTiltedSparse

open CollatzDescent CollatzRunDescent CollatzTiltedFamily CollatzTiltedDensity

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

private def reaches (x d j : Nat) : Prop :=
  ∃ t, 0 < t ∧ t ≤ j ∧ d + 13 * oddCount x t ≤ 7 * t

private theorem reaches_step (x d j : Nat) (hd : 7 < d + 13 * (x%2)) :
    reaches x d (j+1) ↔ reaches (step x) (d + 13 * (x%2) - 7) j := by
  constructor
  · rintro ⟨t, pos, le, good⟩
    obtain ⟨s, rfl⟩ : ∃ s, t = s+1 := ⟨t-1, by omega⟩
    have count := oddCount_le (step x) s
    rw [oddCount_succ] at good
    refine ⟨s, ?_, by omega, ?_⟩ <;> split at good <;> omega
  · rintro ⟨t, pos, le, good⟩
    refine ⟨t+1, by omega, by omega, ?_⟩
    rw [oddCount_succ]
    split <;> omega

private theorem first_spec (n x d j : Nat) (le : j ≤ n) :
    first n x d ≤ j ↔ reaches x d j := by
  induction n generalizing x d j with
  | zero => simp [first, reaches, show j = 0 by omega]; intros; omega
  | succ n ih =>
    cases j with
    | zero =>
      have pos : 0 < first (n+1) x d := by rw [first]; split <;> (try split) <;> omega
      simp [reaches, Nat.not_le_of_gt pos]; intros; omega
    | succ j =>
      by_cases even : x%2 = 0
      · by_cases low : d ≤ 7
        · have hit : reaches x d (j+1) := by
            exact ⟨1, by decide, by omega, by simp [oddCount, even, low]⟩
          simp [first, even, low, hit]
        · rw [reaches_step x d j (by omega), first, if_pos even, if_neg low,
              Nat.succ_le_succ_iff, ih _ _ _ (by omega)]
          simp [step, even]
      · have odd : x%2 = 1 := by omega
        rw [reaches_step x d j (by omega), first, if_neg even,
            Nat.succ_le_succ_iff, ih _ _ _ (by omega)]
        rw [step, if_neg even, odd, show d + 13*1 - 7 = d+6 by omega]

/-- The bit-length test fails for each of the first two parameters. -/
theorem first_exceptions : ¬Returns 0 ∧ ¬Returns 1 := by
  have test (k : Nat) : Returns k ↔ reaches (seed k) 0 ((seed k).log2+1) := by
    simp only [Returns, reaches, Nat.zero_add]
  rw [test 0, test 1]
  rw [← first_spec _ _ _ _ (Nat.le_refl _), ← first_spec _ _ _ _ (Nat.le_refl _)]
  decide

/-- The endpoint and every prior count transfer from a low residue. -/
private theorem lower_bits (x a q T j : Nat) (shift : x = a + 2^T * q) (le : j ≤ T) :
    oddCount x j = oddCount a j := by
  have decomp : x = a + 2^j * (2^(T-j)*q) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le le]
    exact shift
  rw [decomp, oddCount_add_pow_mul]

private theorem seed_shift (a t q : Nat) :
    ∃ z, seed (a+2^t*q) = seed a + 2^(t+2)*z := by
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    obtain ⟨z, shift⟩ := ih
    obtain ⟨p, flip⟩ := seed_lift (a+2^t*q) t
    refine ⟨z+(2*p+1), ?_⟩
    rw [Nat.mul_succ, ← Nat.add_assoc, flip, shift, Nat.mul_add (2^(t+2)) z, Nat.add_assoc]

def ByTime (a j : Nat) := ∃ i, 0 < i ∧ i ≤ j ∧ 13 * oddCount (seed a) i ≤ 7 * i

/-- A successful prefix of length at most t+2 survives every lift by 2^t. -/
theorem transfer (a t q j : Nat) (good : ByTime a j) (le : j ≤ t+2) :
    ByTime (a+2^t*q) j := by
  obtain ⟨i, pos, hi, count⟩ := good
  obtain ⟨z, shift⟩ := seed_shift a t q
  exact ⟨i, pos, hi, by rw [lower_bits _ _ _ _ i shift (by omega)]; exact count⟩

private theorem monotone {a i j : Nat} (h : ByTime a i) (le : i ≤ j) : ByTime a j := by
  obtain ⟨v, pos, hi, count⟩ := h
  exact ⟨v, pos, Nat.le_trans hi le, count⟩

private theorem low_test (a j : Nat) (le : j ≤ 2292)
    (test : first 2292 ((3^(8*a+6) % modulus) / 8) 0 ≤ j) : ByTime a j := by
  have seedmod : 3^(8*a+6)%modulus / 8 = seed a % 2^2292 := by
    rw [modulus, Nat.mod_mul_right_div_self, seed]
    have odd : 3^(8*a+6)%2=1 := by
      rw [Nat.pow_mod, show 3%2 = 1 by decide, Nat.one_pow]
    have positive : 0 < 3^(8*a+6) := Nat.pow_pos (by decide)
    have eq : 3^(8*a+6) / 8 = (3^(8*a+6)-1)/8 := by omega
    rw [eq]
  rw [seedmod, first_spec _ _ _ _ le] at test
  obtain ⟨i, pos, hi, count⟩ := test
  refine ⟨i, pos, hi, ?_⟩
  rw [lower_bits _ _ _ _ i (Nat.mod_add_div (seed a) (2^2292)).symm (by omega)]
  rwa [Nat.zero_add] at count

private theorem digit_eq (i : Nat) : digit i = 3^(8*2^i)%modulus := by
  induction i with
  | zero => rw [digit, Nat.pow_zero, Nat.mul_one, show (3:Nat)^8 = 6561 by decide]; symm; exact Nat.mod_eq_of_lt (by decide)
  | succ i ih =>
    rw [digit, ih, Nat.pow_succ 2 i, ← Nat.mul_assoc, Nat.pow_mul 3 _ 2,
        ← Nat.pow_mod (3^(8*2^i)) 2]

private theorem single (i : Nat) : first 2292 (3^(8*2^i+6)%modulus / 8) 0 = one i := by
  rw [one, digit_eq, Nat.mul_mod_mod, Nat.add_comm (8*2^i), Nat.pow_add]

private theorem double (i j : Nat) :
    first 2292 (3^(8*(2^i+2^j)+6)%modulus / 8) 0 = two i j := by
  rw [two, digit_eq, digit_eq, Nat.mul_mod_mod, Nat.mul_mod _ (3^(8*2^j)),
      Nat.mul_mod_mod 729, ← Nat.mul_mod, Nat.add_comm (8*(2^i+2^j)), Nat.mul_add,
      Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]

private theorem upto_spec (p : Nat → Bool) (n : Nat) (h : upto p n = true)
    (i : Nat) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upto, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

/-- At most two ones among the lowest 2290 bits. -/
def Sparse (k : Nat) : Prop :=
  let a := k % 2^2290
  a = 0 ∨ (∃ i, a = 2^i) ∨ (∃ i j, i < j ∧ a = 2^i + 2^j)

private theorem zero_prefix : ByTime 0 91 := by
  apply low_test 0 91 (by decide)
  decide +kernel

private theorem single_prefix (i : Nat) (small : i < 89)
    (cert : upto check 89 = true) :
    ByTime (2^i) (one i) ∧ one i ≤ 572 := by
  have h := upto_spec check 89 cert i small
  rw [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have valid := h.1
  exact ⟨low_test _ _ (by omega) (by rw [single]; exact Nat.le_refl _), valid⟩

private theorem two_prefix (i j : Nat) (ij : i < j)
    (cert : upto check 89 = true) : ByTime (2^i+2^j) 2292 := by
  by_cases early : i < 89
  · obtain ⟨good, le⟩ := single_prefix i early cert
    by_cases late : one i ≤ j+2
    · have lifted : ByTime (2^i+2^j*1) (one i) := transfer (2^i) j 1 (one i) good late
      rw [Nat.mul_one] at lifted
      exact monotone lifted (by omega)
    · have h := upto_spec check 89 cert i early
      rw [check, Bool.and_eq_true] at h
      have ok := upto_spec _ _ h.2 j (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at ok
      apply low_test _ _ (Nat.le_refl _)
      rw [double]
      exact ok.resolve_left (by omega)
  · have firstBit : ByTime (0+2^i*1) 91 := transfer 0 i 1 91 zero_prefix (by omega)
    rw [Nat.zero_add, Nat.mul_one] at firstBit
    have both : ByTime (2^i+2^j*1) 91 := transfer (2^i) j 1 91 firstBit (by omega)
    rw [Nat.mul_one] at both
    exact monotone both (by decide)

theorem sparse_by_2292 (k : Nat) (h : Sparse k) :
    ByTime k 2292 := by
  have cert := certified
  have low : ByTime (k%2^2290) 2292 := by
    rcases h with zero | ⟨i, singleBit⟩ | ⟨i,j,ij,pair⟩
    · rw [zero]
      exact monotone zero_prefix (by decide)
    · rw [singleBit]
      by_cases small : i < 89
      · obtain ⟨good, le⟩ := single_prefix i small cert
        exact monotone good (by omega)
      · have lifted : ByTime (0+2^i*1) 91 := transfer 0 i 1 91 zero_prefix (by omega)
        rw [Nat.zero_add, Nat.mul_one] at lifted
        exact monotone lifted (by decide)
    · rw [pair]
      exact two_prefix i j ij cert
  have final := transfer (k%2^2290) 2290 (k/2^2290) 2292 low (by decide)
  rw [Nat.mod_add_div] at final
  exact final

/-- The few seeds with potentially shorter deadlines can be tested directly. -/
private def smallPass (k : Nat) : Bool :=
  decide (k < 2) || decide (first (8*k+11) (seed k) 0 ≤ 8*k+11)

private theorem smallCheck : upto smallPass 287 = true := by decide +kernel

private theorem wide_enough (k : Nat) (large : 2 ≤ k) :
    8*k+11 ≤ (seed k).log2+1 := by
  have h : (2:Nat)^(8*k+14) ≤ 3^(8*k+6) := by
    have grow := Nat.pow_le_pow_left (by decide : 2^3 ≤ (3:Nat)^2) (4*k+3)
    rw [← Nat.pow_mul, ← Nat.pow_mul, show 2*(4*k+3) = 8*k+6 by omega] at grow
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) grow
  rw [show 8*k+14 = 8*k+10+4 by omega, Nat.pow_add, show (2:Nat)^4 = 16 by decide] at h
  have lower : 2^(8*k+10) ≤ seed k := by
    have := Nat.two_pow_pos (8*k+10)
    unfold seed
    omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_le_of_lt lower Nat.lt_log2_self)
  omega

/-- Arbitrary higher bits are allowed. Only k = 0 and k = 1 miss the
deadline among parameters with at most two ones in the first 2290 bits. -/
theorem sparse_returns (k : Nat) (h : Sparse k) (large : 2 ≤ k) : Returns k := by
  have width := wide_enough k large
  change ByTime k _
  by_cases small : k < 287
  · have ok := upto_spec _ _ smallCheck k small
    simp only [smallPass, Bool.or_eq_true, decide_eq_true_eq] at ok
    have reached := (first_spec _ _ _ _ (Nat.le_refl _)).mp (ok.resolve_left (by omega))
    simp only [reaches, Nat.zero_add] at reached
    exact monotone (i := 8*k+11) reached width
  · exact monotone (sparse_by_2292 k h) (by omega)

end CollatzTiltedSparse
