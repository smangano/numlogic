import SyncWitness

/-!
# Runs of ones at both ends of a binary word

The size interval fixes the high digits, and the residue fixes the low
digits. The two runs may overlap.
-/

namespace SmallMachineRank.Depth
open SmallMachineRegular (width)
open SmallMachineU.EnvelopeLower

theorem unary_bits (n : ℕ) : bits (2^n-1) = List.replicate n true := by
  apply List.ext_getElem
  · rw [bits_length, SmallMachineU.mersenne_width_input, List.length_replicate]
  intro i _ hi
  rw [List.length_replicate] at hi
  simp [bits, hi]

/-- The canonical word is read low bit first. -/
theorem edge_bits {n k b x : ℕ} (hk : 0 < k) (kn : k ≤ n) (bn : b ≤ n)
    (lo : (2^k-1)*2^(n-k) ≤ x) (hi : x < 2^n) (low : x % 2^b = 2^b-1) :
    0 < x ∧ width x = n ∧ (bits x).take b = List.replicate b true ∧
      (bits x).drop (n-k) = List.replicate k true := by
  have pos : 0 < 2^k-1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hk.ne')
  have bound : x < 2^k*2^(n-k) := by rwa [← pow_add, Nat.add_sub_of_le kn]
  have rem : x-(2^k-1)*2^(n-k) < 2^(n-k) := by
    rw [Nat.sub_mul, Nat.one_mul] at lo ⊢
    omega
  have word := bits_plus pos rem
  rw [Nat.add_sub_of_le lo, unary_bits] at word
  have size : width x = n := by
    rw [← bits_length, word, List.length_append, low_columns, List.length_ofFn,
      List.length_replicate, Nat.sub_add_cancel kn]
  refine ⟨(Nat.mul_pos pos (Nat.two_pow_pos _)).trans_le lo, size, ?_, ?_⟩
  · apply List.ext_getElem
    · rw [List.length_take, bits_length, size, min_eq_left bn, List.length_replicate]
    intro i _ h
    rw [List.length_replicate] at h
    have bit := Nat.testBit_mod_two_pow x b i
    rw [low, Nat.testBit_two_pow_sub_one, decide_eq_true h, Bool.true_and] at bit
    simpa [bits] using bit.symm
  · rw [word, List.drop_left' (by simp [low_columns])]

end SmallMachineRank.Depth
