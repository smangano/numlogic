import Sample
import Endgame
import Asymptotic

/-!
# Counting missed comparisons through a family of finite tests

At a given scale the tested inputs are still distinct at the prescribed
time. Each missed integer at each earlier time can therefore account for
at most one successful test. Width bounds locate every charge below a
common numerical cutoff.
-/

namespace Collatz.Arctic.Heads
open Classical SmallMachineRegular SmallMachineFiveArithmetic SmallMachineRank HeadCount

/-- A uniform positive proportion passes the endpoint tests at each
sufficiently large scale k. -/
def Batch (R : Rel) (reward : ℕ → ℕ) (r B n : ℕ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (S F : ℕ) (x : ℕ → ℕ),
    0 < S ∧ S ≤ 12*k ∧ n*k ≤ F ∧ Function.Injective (fun v => atTime (x v) S) ∧
    (∀ v < 2^F, width (x v) ≤ (n+13)*k) ∧
    Fraction (Finset.range (2^F))
      (fun v => ∃ A d E g, HeadRate.Test R reward r B S (x v) A d E g) ρ

/-- Count missed starts up to and including X. -/
noncomputable def misses (R : Rel) (r B X : ℕ) : ℕ :=
  ((Finset.range (X+1)).filter (Miss R r B)).card

variable {R : Rel} {reward : ℕ → ℕ} {r B n : ℕ}

theorem misses_mono (R : Rel) (r B : ℕ) : Monotone (misses R r B) := by
  intro a b hab
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
  exact ⟨by omega,hx.2⟩


private theorem select_fraction {P : ℕ → Prop} {ρ : ℝ} {F : ℕ}
    (h : Fraction (Finset.range (2^F)) P ρ) :
    ∃ s : Finset ℕ, ρ * 2^F ≤ (s.card : ℝ) ∧ ∀ v ∈ s, v < 2^F ∧ P v := by
  refine ⟨(Finset.range (2^F)).filter P,?_,?_⟩
  · unfold Fraction at h
    rw [Finset.card_range] at h
    push_cast at h
    exact h
  · intro v hv
    simpa only [Finset.mem_filter, Finset.mem_range] using hv

theorem batch_test (h : Batch R reward r B n) :
    ∃ S x A d E g, 0 < S ∧ HeadRate.Test R reward r B S x A d E g := by
  obtain ⟨ρ,hρ,k₀,many⟩ := h
  obtain ⟨S,F,x,start,_,_,_,_,good⟩ := many k₀ le_rfl
  obtain ⟨s,hs,hmem⟩ := select_fraction good
  have pos : 0 < ρ * 2^F := by positivity
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (pos.trans_le hs))
  obtain ⟨A,d,E,g,test⟩ := (hmem v hv).2
  exact ⟨S,x v,A,d,E,g,start,test⟩

private theorem width_lt_pow {x b : ℕ} (h : width x ≤ b) : x < 2^b := by
  induction b generalizing x with
  | zero =>
    have := width_pos (x := x)
    rw [Nat.pow_zero]
    omega
  | succ b ih =>
    by_cases hz : x = 0
    · exact hz.symm ▸ Nat.two_pow_pos _
    rw [width,ite_eq_right hz] at h
    have := ih (x := x/2) (by omega)
    rw [Nat.pow_succ]
    omega

/-- Apply the finite counting lemma with enumerations of the successful
parameters and all misses below the same width cutoff. -/
theorem tested_count {S b : ℕ} (tr : Trans R) (start : 0 < S) (x : ℕ → ℕ)
    (distinct : Function.Injective (fun v => atTime (x v) S))
    (s : Finset ℕ)
    (bound : ∀ v ∈ s, width (x v) + S ≤ b)
    (tests : ∀ v ∈ s, ∃ A d E g, HeadRate.Test R reward r B S (x v) A d E g) :
    s.card ≤ S * misses R r B (2^b) := by
  let t := (Finset.range (2^b+1)).filter (Miss R r B)
  let z := fun i : Fin s.card => x (s.equivFin.symm i).val
  let name := fun j : Fin t.card => (t.equivFin.symm j).val
  refine HeadCount.count (R := R) (reward := reward) (r := r) (B := B) tr start z ?_ ?_ name ?_
  · intro i
    obtain ⟨_,_,_,_,test⟩ := tests _ (s.equivFin.symm i).property
    exact HeadRate.test_band test
  · intro i j same
    exact s.equivFin.symm.injective (Subtype.ext (distinct same))
  · intro i k hk miss
    have w : width (z i) + S ≤ b := bound _ (s.equivFin.symm i).property
    have le : width (atTime (z i) k) ≤ b :=
      (width_ceiling collatz_unit _ _).trans (by omega)
    have lt := width_lt_pow le
    have mem : atTime (z i) k ∈ t :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),miss⟩
    exact ⟨t.equivFin ⟨_,mem⟩,by simp [name]⟩

theorem batch_count (tr : Trans R) (h : Batch R reward r B n) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      c * (2:ℝ)^(n*k) ≤ k * (misses R r B (2^((n+25)*k)) : ℝ) := by
  obtain ⟨ρ,hρ,k₀,many⟩ := h
  refine ⟨ρ/12,by positivity,k₀,?_⟩
  intro k hk
  obtain ⟨S,F,x,start,length,free,distinct,w,good⟩ := many k hk
  obtain ⟨s,hs,hmem⟩ := select_fraction good
  have bound : ∀ v ∈ s, width (x v) + S ≤ (n+25)*k := by
    intro v hv
    have le := w v (hmem _ hv).1
    rw [Nat.add_mul] at le ⊢
    omega
  have count := tested_count tr start x distinct s bound (fun v hv => (hmem v hv).2)
  have le : (s.card : ℝ) ≤ 12 * (k:ℝ) * misses R r B (2^((n+25)*k)) := by
    exact_mod_cast count.trans (Nat.mul_le_mul_right _ length)
  have pow : ρ * (2:ℝ)^(n*k) ≤ ρ * 2^F :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) free) hρ.le
  linarith only [pow,hs,le]


/-- The discrete scale estimates give a bound at every sufficiently
large integer cutoff, with no restriction to powers of two. -/
theorem batch_asymptotic (tr : Trans R) (h : ∀ n : ℕ, 24 ≤ n → Batch R reward r B n)
    (η : ℝ) (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, (X : ℝ)^(1-η) ≤ misses R r B X :=
  asymptotic _ (misses_mono R r B) (fun n hn => batch_count tr (h n hn)) η hη

end Collatz.Arctic.Heads
