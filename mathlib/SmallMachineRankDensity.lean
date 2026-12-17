import SmallMachineRankDense
import SmallMachineRankFlank

/-!
# From upper natural density to many accepted words of a common length

The integer formulation avoids real limits. A fixed reciprocal fraction
works below arbitrarily large cutoffs. Dyadic shells then give a possibly
smaller fixed fraction at arbitrarily large exact binary lengths.
-/
namespace SmallMachineRank.Basin
open SmallMachineRegular SmallMachineU.EnvelopeLower Low

noncomputable def below (P : ℕ → Prop) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range X).filter (fun x => 0 < x ∧ P x)

theorem mem_below {P : ℕ → Prop} {x X : ℕ} :
    x ∈ below P X ↔ x < X ∧ 0 < x ∧ P x := by
  classical
  simp [below]

/-- Positive upper natural density of positive integers in P, measured
using the half-open intervals [0,X) and the threshold 1/e. -/
def PositiveUpperDensity (P : ℕ → Prop) : Prop :=
  ∃ e : ℕ, 0 < e ∧ ∀ N : ℕ, ∃ X ≥ N, X ≤ e * (below P X).card

private theorem binary_scale {x : ℕ} (pos : 0 < x) :
    x < 2^(width x) ∧ 2^(width x) ≤ 2*x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [width,if_neg (by omega),Nat.pow_succ]
    by_cases z : x/2 = 0
    · rw [z,show width 0 = 0 by decide +kernel]
      omega
    have := ih (x/2) (by omega) (by omega)
    omega

private theorem next_shell {P : ℕ → Prop} {L : List Bool → Prop}
    (ok : ∀ x, 0 < x → P x → L (bits x)) (n : ℕ) :
    (below P (2^(n+1))).card ≤ (below P (2^n)).card + countWords L (n+1) := by
  classical
  let A := (words (n+1)).filter L
  have sub : below P (2^(n+1)) ⊆ below P (2^n) ∪ A.image value := by
    intro x hx
    obtain ⟨lt,pos,hp⟩ := mem_below.mp hx
    by_cases small : x < 2^n
    · exact Finset.mem_union.mpr (Or.inl (mem_below.mpr ⟨small,pos,hp⟩))
    rw [Nat.pow_succ] at lt
    have h := width_plus (H:=1) (w:=n) (c:=x-2^n) (by decide) (by omega)
    rw [Nat.one_mul,Nat.add_sub_of_le (Nat.le_of_not_lt small),show width 1 = 1 by decide +kernel] at h
    have len : (bits x).length = n+1 := by rw [bits_length]; omega
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨bits x,Finset.mem_filter.mpr ⟨mem_words.mpr len,ok _ pos hp⟩,value_bits x⟩))
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_image_le (s:=A) (f:=value)) _))

/-- It suffices that every member of P is recognized. No density assumption
is made on every large shell, and the chosen shell may depend on N. -/
theorem dense_of_upper {P : ℕ → Prop} {L : List Bool → Prop}
    (ok : ∀ x, 0 < x → P x → L (bits x)) (dense : PositiveUpperDensity P) :
    Dense L := by
  obtain ⟨e,he,many⟩ := dense
  refine ⟨8*e,by omega,?_⟩
  intro N
  by_contra none
  have few (n : ℕ) (hn : N ≤ n) : (8*e)*countWords L n < 2^n :=
    Nat.lt_of_not_ge (fun h => none ⟨n,hn,h⟩)
  let C := (8*e) * (below P (2^N)).card
  have bound (n : ℕ) (hn : N ≤ n) :
      (8*e)*(below P (2^n)).card ≤ C + 2*2^n := by
    induction n,hn using Nat.le_induction with
    | base => exact Nat.le_add_right C _
    | succ n hn ih =>
      have step := Nat.mul_le_mul_left (8*e) (next_shell ok n)
      rw [Nat.mul_add] at step
      have small := few (n+1) (by omega)
      rw [Nat.pow_succ] at small step ⊢
      omega
  obtain ⟨X,hX,large⟩ := many (C + 2^N)
  have pos : 0 < X := by have := Nat.two_pow_pos N; omega
  obtain ⟨lt,hi⟩ := binary_scale pos
  have size : N ≤ width X := by
    by_contra h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : width X ≤ N)
    omega
  have sub : below P X ⊆ below P (2^width X) := by
    intro x hx
    obtain ⟨h,xp,hp⟩ := mem_below.mp hx
    exact mem_below.mpr ⟨Nat.lt_trans h lt,xp,hp⟩
  have upper := bound _ size
  rw [Nat.mul_assoc] at upper
  have nonzero := Nat.two_pow_pos N
  have := large.trans (Nat.mul_le_mul_left e (Finset.card_le_card sub))
  omega

end SmallMachineRank.Basin
