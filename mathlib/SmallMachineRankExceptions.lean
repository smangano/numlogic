import SmallMachineRankExposure
import SmallMachineRankPrefixes
import SmallMachineRankReciprocal

/-!
# Covering the odd counts at which an exposed run could be absent

Work at one of the good denominators Q. For a fixed prefix, at most
32 Q/B odd counts can lead to its binary interval, where B = 2^(q*k).
Include the next interval too, since the high part is H·3^s minus one.
Separately remove every odd count attained during a small-gain tick.
-/
namespace SmallMachineRank.Low
open SmallMachineRegular SmallMachineFiveArithmetic Finset

def Spaced (Q : ℕ) : Prop :=
  ∀ (H B P : ℕ), 0 < H → 0 < B → B ≤ Q → B ≤ P →
    ∀ S : Finset ℕ, (∀ s ∈ S, s < 2*Q ∧
      ∃ v : ℕ, P * 2^v ≤ H * 3^s ∧ H * 3^s < (P+1)*2^v) → S.card * B ≤ 32 * Q

private theorem cover {Q H B : ℕ} (sp : Spaced Q) (hH : 0 < H)
    (hB : 0 < B) (bQ : B ≤ Q) (bad : Finset ℕ) (base : ∀ p ∈ bad, B ≤ p) :
    ∃ E : Finset ℕ, E.card * B ≤ bad.card * (64 * Q) ∧
      ∀ s, s < 2*Q → ∀ p ∈ bad, ∀ v : ℕ,
        p * 2^v ≤ H * 3^s → H * 3^s ≤ (p+1) * 2^v → s ∈ E := by
  classical
  let bin (p : ℕ) := (range (2*Q)).filter (fun s =>
    ∃ v : ℕ, p*2^v ≤ H*3^s ∧ H*3^s < (p+1)*2^v)
  have occ (p : ℕ) (hp : B ≤ p) : (bin p).card * B ≤ 32 * Q := by
    apply sp H B p hH hB bQ hp
    intro s hs
    exact ⟨mem_range.mp (mem_filter.mp hs).1,(mem_filter.mp hs).2⟩
  let both (p : ℕ) := bin p ∪ bin (p+1)
  refine ⟨bad.biUnion both,?_,?_⟩
  · apply le_trans (Nat.mul_le_mul_right _ card_biUnion_le)
    rw [sum_mul]
    have cap : ∀ p ∈ bad, (both p).card * B ≤ 64 * Q := by
      intro p hp
      apply le_trans (Nat.mul_le_mul_right _ (card_union_le _ _))
      rw [Nat.add_mul]
      have h := base p hp
      have := occ p h
      have := occ (p+1) (by omega)
      omega
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum cap
  intro s hs p hp v lo hi
  apply mem_biUnion.mpr
  refine ⟨p,hp,mem_union.mpr ?_⟩
  rcases Nat.lt_or_eq_of_le hi with strict | eq
  · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr hs,v,lo,strict⟩)
  right
  refine mem_filter.mpr ⟨mem_range.mpr hs,v,eq.ge,?_⟩
  rw [eq]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.two_pow_pos _)

/-- All exceptional counts lie in two small finite sets. The first
counts times, so a pause at a given odd count cannot hide an exception. -/
theorem exceptions {q Q k H V c C x : ℕ} (sp : Spaced Q) (hq : 0 < q)
    (bQ : 2^(q*k) ≤ Q)
    (hH : 0 < H) (hc : 0 < c) (cap : c ≤ C) (large : 2*C ≤ Q)
    (lo : 5*Q ≤ V) (sx : x = H*2^V-c) (wx : width x ≤ V+C) :
    ∃ A E : Finset ℕ, A.card ≤ 4*C*2^C*2^(q*k) ∧
      E.card * 2^(q*k) ≤ (2^q-1)^k * (64*Q) ∧
      ∀ t, t ≤ 2*Q → odds c t < 2*Q → odds c t ∉ A ∪ E →
        Mark q x (Nat.repeat (rule false) t x) := by
  obtain ⟨bad,num,base,miss⟩ := prefixes q k hq
  obtain ⟨E,sz,has⟩ := cover sp hH (Nat.two_pow_pos _) bQ bad base
  obtain ⟨A,na,gain⟩ := small_counts c (2^C*2^(q*k)) (2*Q+1) hc
  refine ⟨A,E,?_,le_trans sz (Nat.mul_le_mul_right _ num),?_⟩
  · rw [← Nat.mul_assoc] at na
    exact le_trans na (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)))
  intro t ht hs good
  have high := gain t (by omega) (fun mem => good (mem_union.mpr (Or.inl mem)))
  obtain ⟨p,v,pl,ph,lower,upper,gap,left,right⟩ := exposure hH hc cap large lo ht sx wx high
  by_contra missing
  have hp := miss x _ p _ pl ph left right gap missing
  exact good (mem_union.mpr (Or.inr (has _ hs p hp v lower upper)))

end SmallMachineRank.Low
