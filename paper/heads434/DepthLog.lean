import DepthBounds

/-!
# A conditional depth bound from a logarithmic estimate

The external Diophantine estimate is a hypothesis, stated here in the
one-sided form needed for the proof. We use log z ≤ z − 1 for the ratio
z = 2^d / 3^b to pass to the integer gap in the depth construction.
-/

namespace SmallMachineRank.Depth

/-- A uniform lower bound on positive linear forms in log 2 and log 3.
The constant must also cover the small exponents. -/
def LogGap (C : ℕ) : Prop :=
  ∀ b d : ℕ, 0 < d → (b:ℝ)*Real.log 3 < d*Real.log 2 →
    1 ≤ (C:ℝ)*d^5*(d*Real.log 2-b*Real.log 3)

private lemma relative_gap {C : ℕ} (dioph : LogGap C) {b d : ℕ}
    (lt : 3^b < 2^d) : 3^b ≤ C*d^5*(2^d-3^b) := by
  have hd : 0 < d := by
    by_contra! le
    rw [show d = 0 by omega,pow_zero] at lt
    have := Nat.pow_pos (n := b) (by decide : 0 < 3)
    omega
  have pos : 0 < (3:ℝ)^b := by positivity
  have bigger : (3:ℝ)^b < 2^d := by exact_mod_cast lt
  have logs := Real.log_lt_log pos bigger
  rw [Real.log_pow,Real.log_pow] at logs
  have upper := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)^d / 3^b by positivity)
  rw [Real.log_div (by positivity) pos.ne',Real.log_pow,Real.log_pow,
    div_sub_one pos.ne'] at upper
  have h := (dioph b d hd logs).trans
    (mul_le_mul_of_nonneg_left upper (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ pos,one_mul] at h
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_sub lt.le]
  push_cast
  exact h

/-- For d > 2b the ratio is already at least two. Only the remaining
exponents require the external estimate, and then d ≤ 2A. -/
theorem gap_of_log (C : ℕ) (hc : 1 ≤ C) (dioph : LogGap C)
    (A : ℕ) (hA : 0 < A) : Gap A (C*(2*A)^5) := by
  intro b d _ le lt
  by_cases small : d ≤ 2*b
  · exact (relative_gap dioph lt).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  · have twice : 3^b*2 ≤ 2^d := by
      calc
        _ ≤ (2^2)^b*2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
        _ = 2^(2*b+1) := by rw [← pow_mul,← pow_succ]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    exact (show 3^b ≤ 2^d-3^b by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))

/-- Consequence of the assumed logarithmic estimate for the per-reader budget. -/
theorem log_upper (C : ℕ) (hc : 1 ≤ C) (dioph : LogGap C) (Q : ℕ) :
    depth (per Q) < limitParam (common Q) (Nat.lcmUpto Q)
      (C*(2*bins (common Q) (Nat.lcmUpto Q))^5) := by
  apply depth_gap_upper
  apply gap_of_log C hc dioph
  have := Nat.lcmUpto_pos Q
  unfold bins
  positivity

private lemma lcm_le_pow (Q : ℕ) : Nat.lcmUpto Q ≤ 2^(Q^2) := by
  have dvd : Nat.lcmUpto Q ∣ Q.factorial :=
    lcm_divides (fun _ pos le => Nat.dvd_factorial pos le)
  calc
    _ ≤ Q.factorial := Nat.le_of_dvd (Nat.factorial_pos _) dvd
    _ ≤ Q^Q := Nat.factorial_le_pow _
    _ ≤ (2^Q)^Q := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = _ := by rw [← pow_mul,sq]

private lemma bins_le_pow (Q : ℕ) :
    bins (common Q) (Nat.lcmUpto Q) ≤ 2^(3*Q^2+5) := by
  calc
    _ = Nat.lcmUpto Q*(2*(4*2^common Q+1)) := by unfold bins; ring
    _ ≤ 2^(Q^2)*(2^4*2^common Q) := Nat.mul_le_mul (lcm_le_pow Q)
      (by have := Nat.two_pow_pos (common Q); omega)
    _ = _ := by rw [← pow_add,← pow_add]; congr 1; unfold common; omega

/-- The assumed logarithmic estimate gives a bound exponential in the
square of the reader budget. The factor 96 is 3 times 2^5. -/
theorem log_upper_pow (C : ℕ) (hc : 1 ≤ C) (dioph : LogGap C) (Q : ℕ) :
    depth (per Q) < C*2^(19*Q^2+37) := by
  apply (log_upper C hc dioph Q).trans_le
  let A := bins (common Q) (Nat.lcmUpto Q)
  calc
    _ = C*(96*Nat.lcmUpto Q*A^6) := by unfold limitParam; dsimp [A]; ring
    _ ≤ C*(2^7*2^(Q^2)*(2^(3*Q^2+5))^6) := Nat.mul_le_mul_left C
      (Nat.mul_le_mul (Nat.mul_le_mul (by decide) (lcm_le_pow Q))
        (Nat.pow_le_pow_left (bins_le_pow Q) _))
    _ = _ := by rw [← pow_mul,← pow_add,← pow_add]; congr 2; omega

end SmallMachineRank.Depth
