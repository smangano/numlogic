import SmallMachineRankCut

/-!
# A common deletion in the two binary alignments

Cuts strictly inside the word preserve its leading one in either reading
direction. Read from the low end first, identify the digits on each side
of the deleted block, then reverse the statement for high alignment.
-/

namespace SmallMachineRank.Cut
open SmallMachineRegular SmallMachineU.EnvelopeLower

private theorem width_div_pow (x k : Nat) : width (x / 2^k) = width x - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have half (y : Nat) : width (y / 2) = width y - 1 := by
      by_cases z : y = 0
      · subst y; simp [width]
      rw [width.eq_1 y, if_neg z]
      omega
    rw [half, ih]
    omega

private theorem low_bits {x i j : Nat} (ij : i < j) (hj : j < width x) :
    bits (x / 2^j * 2^i + x % 2^i) = (bits x).take i ++ (bits x).drop j := by
  have rem := Nat.mod_lt x (Nat.two_pow_pos i)
  have shifted := width_div_pow (x / 2^j * 2^i + x % 2^i) i
  have div : (x / 2^j * 2^i + x % 2^i) / 2^i = x / 2^j := by
    rw [Nat.add_comm (_ * _), Nat.add_mul_div_right _ _ (Nat.two_pow_pos i),
        Nat.div_eq_of_lt rem, Nat.zero_add]
  rw [div, width_div_pow] at shifted
  have take_len : ((bits x).take i).length = i := by
    rw [List.length_take, bits_length]; omega
  apply List.ext_getElem
  · rw [bits_length, List.length_append, take_len, List.length_drop, bits_length]
    omega
  intro k _ _
  by_cases h : k < ((bits x).take i).length
  · rw [List.getElem_append_left h, List.getElem_take]
    rw [take_len] at h
    simp only [bits, List.getElem_ofFn, Nat.mul_comm (x / 2^j) (2^i),
      Nat.testBit_two_pow_mul_add _ rem, if_pos h, Nat.testBit_mod_two_pow,
      decide_eq_true h, Bool.true_and]
  · rw [List.getElem_append_right (Nat.le_of_not_gt h), List.getElem_drop]
    rw [take_len] at h
    simp only [bits, List.getElem_ofFn, Nat.mul_comm (x / 2^j) (2^i),
      Nat.testBit_two_pow_mul_add _ rem, if_neg h, Nat.testBit_div_two_pow]
    unfold bits at take_len
    rw [take_len, Nat.add_comm j]

theorem word_splice (high : Bool) {x i j : Nat} (hi : 0 < i) (ij : i < j)
    (hj : j < width x) :
    word high (splice high x i j) = (word high x).take i ++ (word high x).drop j := by
  cases high
  · exact low_bits ij hj
  · change (bits (x / 2^(width x - i) * 2^(width x - j) + x % 2^(width x - j))).reverse = _
    rw [low_bits (by omega) (by omega : width x - i < width x), List.reverse_append]
    change _ = (bits x).reverse.take i ++ (bits x).reverse.drop j
    rw [List.take_reverse, List.drop_reverse, bits_length]

theorem width_splice (high : Bool) {x i j : Nat} (hi : 0 < i) (ij : i < j)
    (hj : j < width x) : width (splice high x i j) = width x - (j-i) := by
  have len (y : Nat) : (word high y).length = width y := by
    cases high <;> simp [word, bits_length]
  rw [← len (splice high x i j), word_splice high hi ij hj, List.length_append,
      List.length_take, List.length_drop, len]
  omega

end SmallMachineRank.Cut
