import SmallMachineRankDensity
import SmallMachineRankGuard

/-!
# Density of offsets for a flank admitting bounded corrections

All binary words are read from their low bit. The offset of a word d
is its distance from the next power of two at the width of d.
-/
namespace SmallMachineRank.Basin
open SmallMachineRank.Low SmallMachineU.EnvelopeLower

def Offset {q : ℕ} (D : DFA Bool q) (L : List Bool) (c : ℕ) : Prop :=
  ∃ d : List Bool, 0 < value d ∧ Link D d = Link D L ∧ c + value d = 2^d.length

/-- Extending a canonical word by high ones preserves its offset.
Thus a common width N recovers the original low bits from the offset
alone, even when the original widths differ. -/
theorem offset_pad {d : List Bool} (hd : d.getLast? = some true) {N : ℕ}
    (le : d.length ≤ N) :
    bits (2^N - (2^d.length - value d)) = d ++ List.replicate (N-d.length) true := by
  have last : (d ++ List.replicate (N-d.length) true).getLast? = some true := by
    rw [List.getLast?_append,List.getLast?_replicate,hd]
    split <;> rfl
  obtain ⟨x,_,e⟩ := of_bits _ last
  have h := marked_value (N-d.length) d []
  rw [List.append_nil,← e,value_bits,value,Nat.zero_add,Nat.one_mul,Nat.sub_add_cancel le] at h
  rwa [← h]

/-- Each n-bit middle can be recovered from a positive offset below
2^(C+n) and the length of its low correction. The high correction's
length is unnecessary because all offsets can be padded to width C+n. -/
theorem offset_count {q C : ℕ} (D : DFA Bool q) (L : List Bool)
    (hw : Guard.Wraps D C L) (n : ℕ) :
    2^n ≤ (C+1) * (below (Offset D L) (2^(C+n))).card := by
  let X := 2^(C+n)
  let codes := Finset.range (C+1) ×ˢ below (Offset D L) X
  let recover := fun p : ℕ × ℕ => ((bits (X-p.2)).drop p.1).take n
  have covered : words n ⊆ codes.image recover := by
    intro v hv
    have len := mem_words.mp hv
    obtain ⟨a,b,size,last,link⟩ := hw v
    let d := a ++ v ++ b
    have hd : d.getLast? = some true := by
      rw [show d = a ++ v ++ b from rfl,List.getLast?_append,last]
      rfl
    have le : d.length ≤ C+n := by
      simp only [d,List.length_append]
      omega
    have pos : 0 < value d := by
      obtain ⟨x,hx,e⟩ := of_bits d hd
      rwa [← e,value_bits]
    let c := 2^d.length - value d
    have low : c ∈ below (Offset D L) X := by
      have less := value_bound d
      have cap : 2^d.length ≤ X := Nat.pow_le_pow_right (by decide) le
      unfold c
      exact mem_below.mpr ⟨by omega,by omega,d,pos,link,Nat.sub_add_cancel less.le⟩
    refine Finset.mem_image.mpr ⟨(a.length,c),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),low⟩,?_⟩
    change ((bits (2^(C+n) - (2^d.length - value d))).drop a.length).take n = v
    rw [offset_pad hd le]
    unfold d
    rw [List.append_assoc (a ++ v),List.append_assoc a,List.drop_left,← len,List.take_left]
  have h := (Finset.card_le_card covered).trans Finset.card_image_le
  rw [card_words,Finset.card_product,Finset.card_range] at h
  exact h

theorem offset_density {q C : ℕ} (D : DFA Bool q) (L : List Bool)
    (hw : Guard.Wraps D C L) : PositiveUpperDensity (Offset D L) := by
  refine ⟨2^C * (C+1),Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _),?_⟩
  intro N
  have le : N ≤ 2^(C+N) := Nat.le_trans (by omega : N ≤ C+N) Nat.lt_two_pow_self.le
  refine ⟨2^(C+N),le,?_⟩
  have h := Nat.mul_le_mul_left (2^C) (offset_count D L hw N)
  rwa [← Nat.pow_add,← Nat.mul_assoc] at h

end SmallMachineRank.Basin
