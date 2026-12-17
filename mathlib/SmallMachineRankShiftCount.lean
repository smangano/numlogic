import SmallMachineRankGuard
import SmallMachineRankParity
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Counting failures after shifting the seed

The last earlier drop moves the seed by i ticks. If i is no larger
than the fixed prefix length, the shifted seed and i determine the
entire prescribed parity word beyond the prefix. Thus there is no need
to count every possible predecessor of the shifted seed.
-/
namespace SmallMachineRank.Entropy
open SmallMachineRegular SmallMachineFiveArithmetic SmallMachineU.EnvelopeLower Low

def Fails (R : Rel) (cut n z : ℕ) : Prop :=
  width z = n ∧ (∀ t, t ≤ n → cut < Nat.repeat (rule false) t z) ∧
    (∀ t, 0 < t → t ≤ n → ¬ R z (Nat.repeat (rule false) t z))

noncomputable def failures (R : Rel) (cut n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2^n)).filter (Fails R cut n)

@[simp] theorem mem_failures {R : Rel} {cut n z : ℕ} :
    z ∈ failures R cut n ↔ Fails R cut n z := by
  classical
  rw [failures,Finset.mem_filter,Finset.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have lt := value_bound (bits z)
  rwa [value_bits,bits_length,h.1] at lt

/-- The part of the parity word at and after tick a survives a shift
through any earlier tick i. -/
theorem parity_shift (x : ℕ) {i a N : ℕ} (hi : i ≤ a) (ha : a ≤ N) :
    (parity (Nat.repeat (rule false) i x) (N-i)).drop (a-i) = (parity x N).drop a := by
  have append := parity_append x i (N-i)
  rw [Nat.add_sub_of_le (hi.trans ha)] at append
  rw [append,List.drop_append,List.drop_eq_nil_of_le (as:=parity x i) (i:=a)
        (by rwa [parity_length]),
      List.nil_append,parity_length]

/-- Suppose each prescribed parity word yields a seed with the marker
throughout the indicated time window. Pass to the last earlier drop.
At one of the possible output widths, a fraction of the original words
survive as distinct seeds with no drop for their entire bit length. -/
theorem shift_count {q N L B a m t₀ cut : ℕ} {R : Rel} (tr : Trans R)
    (u : List Bool) (S : Finset (List Bool)) (pos : 0 < t₀) (start : t₀ ≤ a)
    (large : width cut + t₀ ≤ N+L) (am : a+m = N)
    (witness : ∀ w ∈ S, ∃ x : ℕ, N+L ≤ width x ∧ width x ≤ N+L+B ∧
      (parity x N).drop a = w ∧
      (∀ y, 0 < y → Guard.Padded u q (width x) (bits y) → ¬ R x y) ∧
      ∀ t, t₀ ≤ t → t ≤ N+L+B+2*t₀ →
        Guard.Padded u q (width x) (bits (Nat.repeat (rule false) t x))) :
    ∃ n, N+L ≤ n+t₀ ∧ n ≤ N+L+B+t₀ ∧
      S.card ≤ (B+2*t₀+1)*t₀*(failures R cut n).card := by
  let band := Finset.Icc (N+L-t₀) (N+L+B+t₀)
  let read := fun p : ℕ × ℕ => (parity p.2 (N-p.1)).drop (a-p.1)
  let bucket := fun n => (Finset.range t₀ ×ˢ failures R cut n).image read
  have cover : S ⊆ band.biUnion bucket := by
    intro w hw
    obtain ⟨x,lo,hi,word,exclude,marker⟩ := witness w hw
    obtain ⟨i,ii,loss,gain,safe,reject⟩ :=
      Guard.window tr collatz_unit (B:=cut) pos (by omega) (large.trans lo) exclude marker
    let z := Nat.repeat (rule false) i x
    have in_band : width z ∈ band := Finset.mem_Icc.mpr ⟨by unfold z; omega,by unfold z; omega⟩
    have enough : width z ≤ N+L+B+2*t₀-i := by unfold z; omega
    have hz : z ∈ failures R cut (width z) :=
      mem_failures.mpr ⟨rfl,fun t le => safe t (le.trans enough),
        fun d hd le => reject d hd (le.trans enough)⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨width z,in_band,Finset.mem_image.mpr ⟨(i,z),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr ii,hz⟩,?_⟩⟩
    exact (parity_shift x (i:=i) (a:=a) (N:=N) (by omega) (by omega)).trans word
  have nonempty : band.Nonempty := ⟨N+L,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  obtain ⟨n,hn,best⟩ := Finset.exists_max_image band (fun n => (failures R cut n).card) nonempty
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
  refine ⟨n,by omega,hi,?_⟩
  have size : band.card = B+2*t₀+1 := by rw [Nat.card_Icc]; omega
  rw [← size,Nat.mul_assoc]
  apply (Finset.card_le_card cover).trans
  apply Finset.card_biUnion_le_card_mul
  intro k hk
  apply Finset.card_image_le.trans
  rw [Finset.card_product,Finset.card_range]
  exact Nat.mul_le_mul_left _ (best k hk)

end SmallMachineRank.Entropy
