import Mathlib

/-!
# Upgrading scaled counts to a bound at every cutoff

The family parameter n is fixed before sending k to infinity. The
constant in the scaled lower bound can depend on n, and the first
usable k can also depend on n. For one prescribed exponent loss,
choose n once, interpolate the geometric cutoffs by monotonicity,
and absorb the factor k and the reciprocal constant in two bits per k.
-/

namespace Collatz.Arctic.Heads

private theorem absorb {c : ℝ} {n k : ℕ} (hc : 0 < c) (hn : 2 ≤ n)
    (hk : 1 / c ≤ k) :
    (k:ℝ) * 2^((n-2)*k) ≤ c * 2^(n*k) := by
  have pow : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have one : 1 ≤ c * 2^k := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp (hk.trans pow)
  have e : n*k = k+k+(n-2)*k := by
    have := congrArg (fun a => a*k) (Nat.sub_add_cancel hn)
    rw [Nat.add_mul] at this
    omega
  calc
    _ ≤ (c * 2^k) * 2^k * 2^((n-2)*k) :=
      mul_le_mul_of_nonneg_right (pow.trans
        (le_mul_of_one_le_left (by positivity) one)) (by positivity)
    _ = _ := by rw [e,pow_add _ (k+k),pow_add]; ring

private theorem interpolate {n k X : ℕ} {ε : ℝ}
    (hn : 2 ≤ n) (hk : n+25 ≤ k)
    (top : X ≤ 2^((n+25)*(k+1))) (hε : 0 < ε) (hε' : ε ≤ 1)
    (slack : 28 ≤ (n:ℝ)*ε) :
    (X:ℝ)^(1-ε) ≤ (2:ℝ)^((n-2)*k) := by
  have top' : (X:ℝ) ≤ 2^((n+25)*(k+1)) := by exact_mod_cast top
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) top' (sub_nonneg.mpr hε')).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have room : (n:ℝ)+25 ≤ k := by exact_mod_cast hk
  have nonneg : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  push_cast [Nat.cast_sub hn]
  linarith only [room, mul_le_mul_of_nonneg_right slack (Nat.cast_nonneg k),
    mul_nonneg (add_nonneg nonneg (by norm_num : (0:ℝ) ≤ 25)) hε.le,
    mul_nonneg (Nat.cast_nonneg k) hε.le]

/-- If each fixed scale n gives enough distinct witnesses for every
large k, their logarithmic counting exponent is one. -/
theorem asymptotic (M : ℕ → ℕ) (mono : Monotone M)
    (many : ∀ n : ℕ, 24 ≤ n → ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k,
      k₀ ≤ k → c * (2 : ℝ)^(n*k) ≤ k * (M (2^((n+25)*k)) : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (X:ℝ)^(1-ε) ≤ (M X : ℝ) := by
  intro ε hε
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  obtain ⟨a,ha⟩ := exists_nat_gt (28/δ)
  let n := a+24
  have hn : 24 ≤ n := by unfold n; omega
  have slack : 28 ≤ (n:ℝ)*δ := by
    apply (div_le_iff₀ hδ).mp
    exact ha.le.trans (by unfold n; push_cast; linarith)
  obtain ⟨c,hc,k₀,estimate⟩ := many n hn
  obtain ⟨d,hd⟩ := exists_nat_gt (1/c)
  let k₁ := k₀ + d + n + 25
  refine ⟨2^((n+25)*k₁),?_⟩
  intro X hX
  have hx : 1 ≤ X := le_trans (Nat.two_pow_pos _) hX
  let k := Nat.log 2 X / (n+25)
  have big : k₁ ≤ k := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < n+25)).mpr
    rw [Nat.mul_comm]
    exact Nat.le_log_of_pow_le (by decide) hX
  unfold k₁ at big
  have le : 2^((n+25)*k) ≤ X := by
    refine le_trans (Nat.pow_le_pow_right (by decide) ?_) (Nat.pow_log_le_self 2 (by omega))
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have top : X ≤ 2^((n+25)*(k+1)) := by
    refine (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le.trans
      (Nat.pow_le_pow_right (by decide) ?_)
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < n+25)).mp (Nat.lt_succ_self k)
  have hk : 1/c ≤ (k:ℝ) := hd.le.trans (by exact_mod_cast (show d ≤ k by omega))
  have bound : (2:ℝ)^((n-2)*k) ≤ M (2^((n+25)*k)) := by
    have pos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    exact le_of_mul_le_mul_left ((absorb hc (by omega : 2 ≤ n) hk).trans
      (estimate k (by omega))) pos
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  calc
    _ ≤ (X:ℝ)^(1-δ) := Real.rpow_le_rpow_of_exponent_le hx' (sub_le_sub_left (min_le_left _ _) _)
    _ ≤ (2:ℝ)^((n-2)*k) := interpolate (by omega) (by omega) top hδ (min_le_right _ _) slack
    _ ≤ _ := bound.trans (by exact_mod_cast mono le)

end Collatz.Arctic.Heads
