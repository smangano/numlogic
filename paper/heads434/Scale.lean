import Endpoint
import ScoreBridge

/-!
# From expanding parity blocks to usable endpoint estimates

The upper arithmetic error from the two marginal laws is small uniformly
in the endpoint index. A given lower bound on the minimum length of either
block can be enforced at the same time as a linear gain in digit length.
-/

namespace Collatz.Arctic.Heads

/-- Exponential size bounds before the final fixed binary suffix. -/
private theorem high_pow {F K τ e Q ν a b : ℕ}
    (ht : 1 ≤ τ) (ht' : τ < 2^K) (he : e < Q) (hν : ν < 2^F)
    (lo : 2^a ≤ Q) (hi : Q ≤ 2^b) :
    2^(a+F) ≤ high F τ e Q ν ∧ high F τ e Q ν < 2^(b+F+K) := by
  have small : 2^F ≤ τ * 2^F + ν :=
    le_trans (Nat.le_mul_of_pos_left _ ht) (Nat.le_add_right _ _)
  have large : τ * 2^F + ν + 1 ≤ 2^(F+K) := by
    have := Nat.mul_le_mul_right (2^F) ht'
    rw [Nat.succ_mul] at this
    rw [Nat.add_comm F K, Nat.pow_add]
    omega
  unfold high
  constructor
  · rw [pow_add]
    exact (Nat.mul_le_mul lo small).trans (Nat.le_add_left _ _)
  · rw [Nat.add_assoc, pow_add _ b]
    have bound := Nat.mul_le_mul hi large
    rw [Nat.mul_succ] at bound
    omega

/-- Include the g-bit suffix without losing either length bound. -/
theorem finish_range {F K τ e Q ν a b p g : ℕ}
    (ht : 1 ≤ τ) (ht' : τ < 2^K) (he : e < Q) (hp : p < 2^g) (hν : ν < 2^F)
    (lo : 2^a ≤ Q) (hi : Q ≤ 2^b) :
    0 < finish F τ e Q p g ν ∧
    g+a+F ≤ lenT (finish F τ e Q p g ν) ∧ lenT (finish F τ e Q p g ν) < g+b+F+K := by
  obtain ⟨left,right⟩ := high_pow ht ht' he hν lo hi
  have lower : 2^(g+a+F) ≤ finish F τ e Q p g ν := by
    rw [Nat.add_assoc, pow_add _ g]
    exact (Nat.mul_le_mul_left _ left).trans (Nat.le_add_left _ _)
  have upper : finish F τ e Q p g ν < 2^(g+b+F+K) := by
    have bound := Nat.mul_le_mul_left (2^g) right
    rw [Nat.mul_succ] at bound
    rw [Nat.add_assoc g, Nat.add_assoc g, pow_add _ g]
    unfold finish
    omega
  have pos := lt_of_lt_of_le (Nat.two_pow_pos _) lower
  exact ⟨pos, fam_le_lenT lower, fam_lenT_lt pos.ne' upper⟩

private theorem scale_tv {δ : ℝ} {Q F K d Δ : ℕ}
    (hδ : 0 < δ) (hd : (4:ℝ) ≤ δ * 2^d) (hΔ : 3 / (2:ℝ)^Δ ≤ δ)
    (le : Q * 2^d ≤ 2^(F+K)) :
    ((3:ℝ)/2^Δ + 4 * Q / 2^(F+K))/2 ≤ δ := by
  have le' : (Q:ℝ) * 2^d ≤ 2^(F+K) := by exact_mod_cast le
  have tv : 4 * (Q:ℝ) / 2^(F+K) ≤ δ := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ δ * 2^d * Q := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)
      _ = δ * ((Q:ℝ)*2^d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left le' hδ.le
  linarith

/-- The number of free bits is between n k and n k + P for n ≥ 24.
A linear expansion at the end of k parity blocks therefore leaves room
for both long random windows and for arbitrary fixed headers and suffixes. -/
theorem scale (r g s₀ K P L Δ n : ℕ) (δ : ℝ) (η : ℚ)
    (hδ : 0 < δ) (hη : 0 < η) (hΔ : 3 / (2:ℝ)^Δ ≤ δ) (hn : 24 ≤ n) :
    ∃ k₀ : ℕ, ∀ (k m s F w : ℕ),
      k₀ ≤ k → 8*k ≤ m → m ≤ 11*k → 2^(m+⌈η*k⌉₊) ≤ 3^s → s ≤ m →
      n*k ≤ F → F ≤ n*k+P → w ≤ r →
      let Q : ℕ := 3^(s₀+s+w)
      (∃ b : ℕ, L ≤ b ∧ 2^(b+Δ+K) ≤ Q ∧ Q < 2^(b+Δ+K+1) ∧
        ((3:ℝ)/2^Δ + 4 * Q / 2^(F+K))/2 ≤ δ) ∧
      ∀ (τ e p j ν : ℕ), 1 ≤ τ → τ < 2^K → e < Q → j ≤ g → p < 2^(g-j) → ν < 2^F →
        let Y := finish F τ e Q p (g-j) ν
        ((K-1+F+g+m+g : ℕ):ℝ) + (η:ℝ)/2*k ≤ lenT Y ∧ lenT Y ≤ (n+36)*k := by
  obtain ⟨d,hd⟩ := exists_nat_gt (4/δ)
  have hp : 4 ≤ δ * (2:ℝ)^d := by
    have hpow : (d:ℝ) ≤ 2^d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
    linarith only [(div_lt_iff₀ hδ).mp hd, mul_le_mul_of_nonneg_left hpow hδ.le]
  have hη' : (0:ℝ) < η := by exact_mod_cast hη
  obtain ⟨T,hT⟩ := exists_nat_gt (2 * ((K:ℝ)+2*g) / η)
  refine ⟨T + L + Δ + K + P + 2*(s₀+r) + d + g, ?_⟩
  intro k m s F w hk hmk hmk' exp hsm hF hF' hw Q
  have hnk := Nat.mul_le_mul_right k hn
  have lo : 2^(m+⌈η*k⌉₊) ≤ Q := exp.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hi : Q ≤ 2^(2*(s₀+s+w)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _
  constructor
  · let l := Nat.log 2 Q
    have lmin : L + Δ + K ≤ l := Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_right (by decide) (by omega)).trans lo)
    have hl : 2^l ≤ Q := Nat.pow_log_le_self _ (by dsimp [Q]; positivity)
    have hl' : Q < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
    refine ⟨l - (Δ+K), by omega, ?_, ?_, ?_⟩
    · rwa [show l - (Δ+K) + Δ + K = l by omega]
    · rwa [show l - (Δ+K) + Δ + K = l by omega]
    · apply scale_tv hδ hp hΔ
      refine (Nat.mul_le_mul_right _ hi).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  intro τ e p j ν ht ht' he hj hp' hν Y
  obtain ⟨_,lower,upper⟩ := finish_range ht ht' he hp' hν lo hi
  change ((K-1+F+g+m+g : ℕ):ℝ) + (η:ℝ)/2*k ≤ lenT (finish F τ e Q p (g-j) ν) ∧
    lenT (finish F τ e Q p (g-j) ν) ≤ (n+36)*k
  refine ⟨?_,by rw [Nat.add_mul]; omega⟩
  have hTk : (T:ℝ) ≤ k := by exact_mod_cast (show T ≤ k by omega)
  have ceil : (η:ℝ)*k ≤ (⌈η*k⌉₊:ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr (Nat.le_ceil (η*k))
    push_cast at h
    exact h
  have sz : m+⌈η*k⌉₊+F ≤ lenT (finish F τ e Q p (g-j) ν) := by omega
  have sz' : (m:ℝ)+⌈η*k⌉₊+F ≤ lenT (finish F τ e Q p (g-j) ν) := by exact_mod_cast sz
  have sub : ((K-1:ℕ):ℝ) ≤ K := by exact_mod_cast Nat.sub_le K 1
  push_cast
  linarith only [sz',sub,ceil,(div_lt_iff₀ hη').mp hT, mul_le_mul_of_nonneg_right hTk hη'.le]

/-- Every endpoint has at least F+1 bits, putting it beyond the cutoff
with enough room for the initial t ticks and the final overshoot. -/
theorem finish_large {F τ e Q p g t r B : ℕ}
    (ht : 1 ≤ τ) (hQ : 0 < Q) (size : t + r + SmallMachineRegular.width B ≤ F)
    (ν : ℕ) :
    0 < finish F τ e Q p g ν ∧
    t + r + SmallMachineRegular.width B < SmallMachineRegular.width (finish F τ e Q p g ν) := by
  have H : 2^F ≤ high F τ e Q ν := by
    unfold high
    exact le_trans (Nat.le_mul_of_pos_left _ ht)
      (le_trans (Nat.le_add_right _ ν)
        (le_trans (Nat.le_mul_of_pos_left _ hQ) (Nat.le_add_left _ _)))
  have h : 2^F ≤ finish F τ e Q p g ν :=
    le_trans H (le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos g)) (Nat.le_add_left _ _))
  have pos := lt_of_lt_of_le (Nat.two_pow_pos _) h
  refine ⟨pos,?_⟩
  rw [SmallMachineRank.Heads.width_lenT pos]
  exact Nat.lt_succ_of_le (size.trans (fam_le_lenT h))

end Collatz.Arctic.Heads
