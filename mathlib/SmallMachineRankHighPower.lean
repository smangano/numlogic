import Mathlib.Tactic.Ring

/-!
# A binary digit of the ternary multiplier

For K ≥ 3 the exponent 2^(K−2) puts the first nonzero digit of
3^p − 1 at position K, with the units digit at position zero.
Adding multiples of 2^(K−1) preserves this position. This allows
the total odd count to be chosen in a window of fixed length when
K is fixed. Higher bits of the odd factor are unrestricted.
-/
namespace SmallMachineRank.Entropy

theorem high_power {K : ℕ} (hk : 3 ≤ K) :
    ∃ z : ℕ, z % 2 = 1 ∧ 3^(2^(K-2)) = 1 + 2^K*z := by
  induction K, hk using Nat.le_induction with
  | base => exact ⟨1, rfl, rfl⟩
  | succ k hk ih =>
    obtain ⟨z,odd,e⟩ := ih
    refine ⟨z + 2*(2^(k-2)*z*z), by rwa [Nat.add_mul_mod_self_left], ?_⟩
    rw [show k+1-2 = k-2+1 by omega, Nat.pow_succ, Nat.pow_mul, e, Nat.pow_succ 2 k]
    have eq : 2^k = 2^(k-2)*4 := by
      rw [show 4 = 2^2 by decide, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [eq]
    ring

/-- The bit at position K stays set on a whole residue class. -/
theorem high_power_mod {K p : ℕ} (hk : 3 ≤ K) (hp : p % 2^(K-1) = 2^(K-2)) :
    ∃ z : ℕ, z % 2 = 1 ∧ 3^p = 1 + 2^K*z := by
  have e := Nat.mod_add_div p (2^(K-1))
  rw [hp] at e
  have all (n : ℕ) :
      ∃ z : ℕ, z % 2 = 1 ∧ 3^(2^(K-2) + 2^(K-1)*n) = 1 + 2^K*z := by
    induction n with
    | zero => simpa using high_power hk
    | succ n ih =>
      obtain ⟨z,odd,eq⟩ := ih
      obtain ⟨w,_,power⟩ := high_power (K:=K+1) (by omega)
      rw [show K+1-2 = K-1 by omega, Nat.pow_succ 2 K] at power
      refine ⟨z + 2*(w + 2^K*z*w), by rwa [Nat.add_mul_mod_self_left], ?_⟩
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.pow_add, eq, power]
      ring
  exact e ▸ all (p / 2^(K-1))

theorem high_power_residue (K p₀ : ℕ) (hk : 3 ≤ K) :
    ∃ p : ℕ, p₀ ≤ p ∧ p < p₀ + 2^(K-1) ∧ p % 2^(K-1) = 2^(K-2) := by
  let q := 2^(K-1)
  let r := 2^(K-2)
  have qp : 0 < q := Nat.two_pow_pos _
  have rp : 0 < r := Nat.two_pow_pos _
  have small : r < q := by
    unfold q r
    rw [show K-1 = K-2+1 by omega, Nat.pow_succ]
    have := Nat.two_pow_pos (K-2)
    omega
  have e := Nat.mod_add_div p₀ q
  have h := Nat.mod_lt p₀ qp
  change ∃ p : ℕ, p₀ ≤ p ∧ p < p₀+q ∧ p % q = r
  by_cases lo : p₀ % q ≤ r
  · refine ⟨r+q*(p₀/q), by omega, by omega, ?_⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
  · refine ⟨r+q*(p₀/q+1), ?_, ?_, ?_⟩
    · rw [Nat.mul_succ]; omega
    · rw [Nat.mul_succ]; omega
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]

theorem high_power_window (K p₀ : ℕ) (hk : 3 ≤ K) :
    ∃ p : ℕ, p₀ ≤ p ∧ p < p₀ + 2^(K-1) ∧
      ∃ z : ℕ, z % 2 = 1 ∧ 3^p = 1 + 2^K*z := by
  obtain ⟨p,lo,hi,eq⟩ := high_power_residue K p₀ hk
  exact ⟨p,lo,hi,high_power_mod hk eq⟩

end SmallMachineRank.Entropy
