import SmallMachineRankBins
import SmallMachineRankWindows
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Covering all ticks at once

In each group of s·2^s bits, restricting the disjoint s-bit slots
to avoid a specified word of length s loses at least half the words.
Use as many groups as the guaranteed growth exposes. Count all possible
odd counts at each tick and discard the low L bits of every bad high
part. The surviving residue works for *every* terminal correction.
-/
namespace SmallMachineRank.Entropy
open SmallMachineRegular SmallMachineU.EnvelopeLower SmallMachineFiveArithmetic
open Low Basin Finset

def stride (s : ℕ) : ℕ := s * 2^s

theorem stride_pos {s : ℕ} (hs : 0 < s) : 0 < stride s :=
  Nat.mul_pos hs (Nat.two_pow_pos _)

theorem half_groups (P : List Bool) (hp : 0 < P.length) (i : ℕ) :
    2^i * countWords (Avoids P) (stride P.length * i) ≤ 2^(stride P.length * i) := by
  let a := 2^P.length-1
  have pos : 0 < a := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hp))
  have eq : a+1 = 2^P.length := Nat.sub_add_cancel (Nat.two_pow_pos _)
  have half : 2*a^(2^P.length) ≤ 2^(stride P.length) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [stride,Nat.pow_mul,← Nat.mul_assoc]
    have h := loss a (2^P.length)
    rw [eq] at h
    exact (Nat.mul_le_mul_right _ (by omega : a*2 ≤ a+2^P.length)).trans h
  have cnt := avoid_count P (2^P.length*i) 0
  rw [Nat.add_zero,← Nat.mul_assoc,Nat.pow_zero,Nat.mul_one,Nat.pow_mul] at cnt
  have bound : countWords (Avoids P) (stride P.length*i) ≤ (a^(2^P.length))^i := cnt
  apply Nat.le_trans (Nat.mul_le_mul_left _ bound)
  rw [← Nat.mul_pow,Nat.pow_mul]
  exact Nat.pow_le_pow_left half i

private theorem group_count {u : List Bool} {q N L B K t p x : ℕ}
    (hu : u.getLast? = some true) (hx : x < 2^N)
    (size : t ≤ N+N)
    (room : stride (Guard.block u q).length * K ≤ L)
    (bad : Finset ℕ)
    (fail : ∀ h ∈ bad, h < 2^(L+B) ∧ tailOdds (x+2^N*h) t = p ∧
      ¬ Guard.Padded u q (N+(L+B)) (bits (Nat.repeat (rule false) t (x+2^N*h))))
    (gain : ∀ h ∈ bad, 2^(t+min L (t/4)) ≤ 3^tailOdds (x+2^N*h) t) :
    bad.card ≤ (2^(L-K)*2^(B+3))*2^(K-min K (t/(4*stride (Guard.block u q).length))) := by
  let P := Guard.block u q
  let J := stride P.length
  let i := min K (t/(4*J))
  let b := J*i
  obtain ⟨w,ew⟩ := List.getLast?_eq_some_iff.mp hu
  have len : 0 < P.length := by simp [P,Guard.block,ew]
  have hj : 0 < J := stride_pos len
  have ik : i ≤ K := Nat.min_le_left _ _
  have kl : K ≤ L := (Nat.le_mul_of_pos_left K hj).trans room
  have bt : b ≤ min L (t/4) := by
    refine le_min ((Nat.mul_le_mul_left J ik).trans room) ?_
    have h : i ≤ t/4/J := by rw [Nat.div_div_eq_div_mul]; exact Nat.min_le_right _ _
    rw [Nat.le_div_iff_mul_le hj,Nat.mul_comm] at h
    exact h
  have bl : b ≤ L := bt.trans (Nat.min_le_left _ _)
  by_cases empty : bad = ∅
  · simp [empty]
  obtain ⟨h,mem⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have pow := gain h mem
  rw [(fail h mem).2.1] at pow
  have lower := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_left bt t)).trans pow
  have est := bin_count hu hx size (by omega : b ≤ L+B) lower bad fail
  have half : 2^i * countWords (Avoids P) b ≤ 2^b := half_groups P len i
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos i)
  apply Nat.le_trans (Nat.mul_le_mul_left _ est)
  rw [← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ half)
  change 2^b * 2^(L+B-b+3) ≤ 2^i * (2^(L-K)*2^(B+3)*2^(K-i))
  repeat rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega


/-- Discard a residue of the L free bits whenever *any* extension of it
by at most B bits could miss the marker. Thus no pigeonhole choice of
a common end length, and no independence of those corrections, is needed. -/
theorem cover {u : List Bool} {q N L B K t₀ : ℕ}
    (hu : u.getLast? = some true) (size : N+L+B+2*t₀ ≤ N+N)
    (room : stride (Guard.block u q).length * K ≤ L)
    (cost : 2^(B+3)*(∑ t ∈ Icc t₀ (N+L+B+2*t₀),
      (t+1)*2^(K-min K (t/(4*stride (Guard.block u q).length)))) < 2^K) :
    Windows u q N L B t₀ := by
  classical
  intro x hx gain
  let T := N+L+B+2*t₀
  let I := Icc t₀ T
  let U := 4*stride (Guard.block u q).length
  let pay := fun t => 2^(K-min K (t/U))
  let A := 2^(L-K)*2^(B+3)
  let miss := fun h t => ¬ Guard.Padded u q (N+L+B)
    (bits (Nat.repeat (rule false) t (x+2^N*h)))
  let row := fun t p => (range (2^(L+B))).filter
    (fun h => tailOdds (x+2^N*h) t = p ∧ miss h t)
  let atTime := fun t => (range (t+1)).biUnion (row t)
  let all := I.biUnion atTime
  have each (t : ℕ) (ht : t ∈ I) (p : ℕ) : (row t p).card ≤ A*pay t := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp ht
    apply group_count (u:=u) (q:=q) (t:=t) (p:=p) hu hx (hi.trans size) room
    · intro h hh
      obtain ⟨bound,e,hm⟩ := mem_filter.mp hh
      exact ⟨mem_range.mp bound,e,by rwa [← Nat.add_assoc]⟩
    · exact fun h _ => gain h t lo hi
  have tick (t : ℕ) (ht : t ∈ I) : (atTime t).card ≤ A*((t+1)*pay t) := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _p ∈ range (t+1), A*pay t := sum_le_sum (fun p _ => each t ht p)
      _ = _ := by rw [sum_const,card_range,Nat.nsmul_eq_mul,Nat.mul_left_comm]
  have len : 0 < (Guard.block u q).length := by
    obtain ⟨w,e⟩ := List.getLast?_eq_some_iff.mp hu
    simp [Guard.block,e]
  have kl := (Nat.le_mul_of_pos_left K (stride_pos len)).trans room
  have total : all.card < 2^L := by
    apply Nat.lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum tick))
    rw [← Finset.mul_sum]
    unfold A
    rw [Nat.mul_assoc]
    have h := Nat.mul_lt_mul_of_pos_left cost (Nat.two_pow_pos (L-K))
    rw [← Nat.pow_add,Nat.sub_add_cancel kl] at h
    exact h
  let lost := all.image (fun h => h % 2^L)
  have free : ¬range (2^L) ⊆ lost := by
    intro sub
    have h := (card_le_card sub).trans card_image_le
    rw [card_range] at h
    exact (Nat.not_le_of_lt total) h
  obtain ⟨j,hj,out⟩ := Finset.not_subset.mp free
  refine ⟨j,mem_range.mp hj,?_⟩
  intro h hh eq t lo hi
  by_contra absent
  apply out
  refine mem_image.mpr ⟨h,mem_biUnion.mpr ⟨t,mem_Icc.mpr ⟨lo,hi⟩,
    mem_biUnion.mpr ⟨tailOdds (x+2^N*h) t,mem_range.mpr
      (Nat.lt_succ_of_le (tailOdds_le _ _)),?_⟩⟩,eq⟩
  exact mem_filter.mpr ⟨mem_range.mpr hh,rfl,absent⟩

end SmallMachineRank.Entropy
