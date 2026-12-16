import SmallMachineRankMarker
import Mathlib.Data.Finset.Prod

/-!
# Counting prefixes with no exposed run of ones

Read the leading bit and then k disjoint blocks of q digits. Each
block must avoid the all-ones value if the entire prefix is above
the end of the seed and no marker is visible. Ignoring runs across
block boundaries gives an upper bound.
-/

namespace SmallMachineRank.Low
open SmallMachineRegular SmallMachineU.EnvelopeLower

private theorem low_ones (q : ℕ) :
    low_columns (2^q-1) q = List.replicate q true := by
  apply List.ext_getElem
  · simp [low_columns]
  intro i _ _
  simp [low_columns]

/-- A prefix ending in q ones produces a marker above the shorter
word whenever all v trailing positions are available for that word. -/
private theorem mark_of_block {q x y p v h : ℕ} (hh : 0 < h)
    (block : p = h*2^q + (2^q-1))
    (lo : p*2^v ≤ y) (hi : y < (p+1)*2^v) (gap : width x ≤ v) :
    Mark q x y := by
  have big := Nat.mul_pos hh (Nat.two_pow_pos q)
  have hp : 0 < p := by omega
  have rem : y - p*2^v < 2^v := by rw [Nat.succ_mul] at hi; omega
  have col := bits_plus hp rem
  rw [Nat.add_sub_of_le lo] at col
  have endpart := bits_plus hh (show 2^q-1 < 2^q from Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  rw [← block,low_ones] at endpart
  refine ⟨low_columns (y-p*2^v) v,bits h,?_,?_⟩
  · rw [col,endpart,List.append_assoc]
  · simpa [low_columns] using gap

/-- There are at most (2^q−1)^k exceptional leading words of length
q*k+1. The same set works for every pair of words and every cut. -/
theorem prefixes (q k : ℕ) (hq : 0 < q) :
    ∃ bad : Finset ℕ, bad.card ≤ (2^q-1)^k ∧ (∀ p ∈ bad, 2^(q*k) ≤ p) ∧
      ∀ x y p v : ℕ, 2^(q*k) ≤ p → p < 2*2^(q*k) → p*2^v ≤ y →
        y < (p+1)*2^v → width x ≤ v → ¬ Mark q x y → p ∈ bad := by
  induction k with
  | zero =>
    refine ⟨{1},by simp,by simp,?_⟩
    intro x y p v h₁ h₂ _ _ _ _
    simp only [Nat.mul_zero,Nat.pow_zero] at h₁ h₂
    exact Finset.mem_singleton.mpr (by omega)
  | succ k ih =>
    obtain ⟨prev,card,base,covers⟩ := ih
    let choices := prev ×ˢ Finset.range (2^q-1)
    let join := fun z : ℕ × ℕ => z.1 * 2^q + z.2
    refine ⟨choices.image join,?_,?_,?_⟩
    · apply Nat.le_trans Finset.card_image_le
      rw [Finset.card_product,Finset.card_range,Nat.pow_succ]
      exact Nat.mul_le_mul_right _ card
    · intro p hp
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
      rw [Nat.mul_succ,Nat.pow_add]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (base _ (Finset.mem_product.mp hz).1))
        (Nat.le_add_right _ _)
    intro x y p v p₁ p₂ lo hi gap miss
    rw [Nat.mul_succ,Nat.pow_add] at p₁ p₂
    rw [← Nat.mul_assoc] at p₂
    have pos : 0 < 2^q := Nat.lt_trans (by decide) (Nat.one_lt_two_pow hq.ne')
    have head := (Nat.le_div_iff_mul_le pos).mpr p₁
    have head' := (Nat.div_lt_iff_lt_mul pos).mpr p₂
    have keep : p / 2^q ∈ prev := by
      apply covers x y _ (q+v) head head' _ _ (by omega) miss
      · rw [Nat.pow_add,← Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) lo
      · rw [Nat.pow_add,← Nat.mul_assoc,Nat.mul_comm (p/2^q+1)]
        exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ p pos))
    have decomp := Nat.div_add_mod p (2^q)
    rw [Nat.mul_comm (2^q)] at decomp
    have digit : p % 2^q < 2^q-1 := by
      by_contra bad
      have := Nat.mod_lt p pos
      apply miss
      exact mark_of_block (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) head)
        (by omega) lo hi gap
    exact Finset.mem_image.mpr ⟨(p / 2^q,p % 2^q),
      Finset.mem_product.mpr ⟨keep,Finset.mem_range.mpr digit⟩,decomp⟩

end SmallMachineRank.Low
