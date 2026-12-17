import DepthBudget

/-!
# One modulus per prime

For each prime up to M, its largest power at most M detects every
failure of divisibility by a smaller power. Together these moduli
have least common multiple equal to that of all numbers through M.
-/

namespace SmallMachineRank.Depth

/-- The largest power of each prime up to M that still fits under M. -/
noncomputable def powers (M : ℕ) : List ℕ :=
  (Nat.primesLE M).toList.map fun p => p ^ Nat.log p M

theorem powers_mem (M d : ℕ) (h : d ∈ powers M) : 0 < d ∧ d ≤ M := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp (Finset.mem_toList.mp hp)
  exact ⟨Nat.pow_pos prime.pos, Nat.pow_log_le_self p (prime.pos.trans_le le).ne'⟩

theorem powers_dvd (M g : ℕ) (h : ∀ d ∈ powers M, d ∣ g) : Nat.lcmUpto M ∣ g := by
  rw [Nat.lcmUpto_eq_prod_pow_log]
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq ne
    exact Nat.coprime_iff_isRelPrime.mp (Nat.coprime_pow_primes _ _
      (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq) ne)
  · intro p hp
    exact h _ (List.mem_map.mpr ⟨p,Finset.mem_toList.mpr hp,rfl⟩)

theorem powers_length (M : ℕ) : (powers M).length = Nat.primeCounting M := by
  rw [powers, List.length_map, Finset.length_toList, Nat.primesLE_card_eq_primeCounting]

end SmallMachineRank.Depth
