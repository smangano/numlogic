import Std

/-!
# Reading an odd Collatz gap in reflected binary Gray code

For an odd state, the number of halvings after forming `3*n+1` is one
plus the length of the terminal run of ones in its Gray code. We state
the identity using divisibility by every power of two.
-/

namespace CollatzGrayGaps

def gray (n : Nat) : Nat := n ^^^ (n / 2)

theorem gray_halve (n : Nat) : gray n / 2 = gray (n / 2) :=
  Nat.xor_div_two

-- For odd n this is (3*n+1)/2. The even branch makes the induction
-- independent of the polarity of the alternating binary suffix.
private def halfTarget (n : Nat) : Nat := 3 * (n / 2) + 1 + n % 2

private theorem gray_target (n k : Nat) :
    2^k ∣ halfTarget n ↔ 2^k ∣ gray n + 1 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have parity : gray n % 2 = 1 ↔ ¬ ((n % 2 = 1) ↔ (n / 2 % 2 = 1)) :=
      Nat.xor_mod_two_eq_one
    by_cases one : gray n % 2 = 1
    · have hn : halfTarget n = 2 * halfTarget (n / 2) := by
        unfold halfTarget
        omega
      have hg : gray n + 1 = 2 * (gray (n / 2) + 1) := by
        have := gray_halve n
        omega
      rw [Nat.pow_succ', hn, hg,
        Nat.mul_dvd_mul_iff_left (by decide : 0 < 2),
        Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
      exact ih (n / 2)
    · have hn : ¬ 2 ∣ halfTarget n := by unfold halfTarget; omega
      have hg : ¬ 2 ∣ gray n + 1 := by omega
      have d : 2 ∣ 2^(k+1) := by rw [Nat.pow_succ']; exact Nat.dvd_mul_right ..
      exact ⟨fun h => False.elim (hn (Nat.dvd_trans d h)),
        fun h => False.elim (hg (Nat.dvd_trans d h))⟩

/-- The odd-to-odd gap is at least k+1 exactly when the low k Gray
digits are all ones. This includes k=0 (the empty suffix). -/
theorem odd_gap_iff_gray_ones (n k : Nat) (odd : n % 2 = 1) :
    2^(k+1) ∣ 3*n+1 ↔ 2^k ∣ gray n + 1 := by
  have h : 3*n+1 = 2 * halfTarget n := by unfold halfTarget; omega
  rw [Nat.pow_succ', h, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
  exact gray_target n k

/-- The odd inverse-branch extension appends two ones in Gray code. -/
theorem gray_extend (n : Nat) (odd : n % 2 = 1) :
    gray (4*n+1) = 4 * gray n + 3 := by
  have a := gray_halve (4*n+1)
  have b := gray_halve (2*n)
  rw [show (4*n+1)/2 = 2*n by omega] at a
  rw [show (2*n)/2 = n by omega] at b
  have low : gray (4*n+1) % 4 = 3 := by
    calc
      _ = ((4*n+1) % 4 ^^^ (4*n+1)/2 % 4) := Nat.xor_mod_two_pow (n := 2)
      _ = (1 ^^^ 2) := by congr 1 <;> omega
      _ = 3 := by decide
  omega

theorem triple_extend (n : Nat) : 3 * (4*n+1) + 1 = 4 * (3*n+1) := by
  omega

private theorem gray_mod_eight (n : Nat) : gray n % 8 = gray (n % 16) % 8 := by
  calc
    _ = (n % 8 ^^^ n / 2 % 8) := Nat.xor_mod_two_pow (n := 3)
    _ = (n % 16 % 8 ^^^ n % 16 / 2 % 8) := by congr 1 <;> omega
    _ = _ := (Nat.xor_mod_two_pow (n := 3)).symm

/-- At an odd pair boundary the two input residues for aligned pairs can
be read from three Gray bits. -/
theorem gray_aligned_residues (n : Nat) (odd : n % 2 = 1) :
    (gray n % 8 = 6 ↔ n % 16 = 11) ∧ (gray n % 8 = 5 ↔ n % 16 = 9) := by
  have table : ∀ r : Fin 16, r.val % 2 = 1 →
      (gray r.val % 8 = 6 ↔ r.val = 11) ∧ (gray r.val % 8 = 5 ↔ r.val = 9) := by
    decide
  rw [gray_mod_eight]
  exact table ⟨n % 16, by omega⟩ (by change n % 16 % 2 = 1; omega)

end CollatzGrayGaps
