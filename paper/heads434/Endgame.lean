import ScoreBridge
import Mathlib

/-!
# Rounding a visible rate to a finite test

The score can be compared to the same real rate at the source and
every admissible endpoint, with different inequalities. Round the rate
down. This helps the endpoint inequalities, so we need to pay for
rounding only at the source. The strict margin lets us absorb this cost
by increasing the common denominator.
-/

namespace SmallMachineRank.Heads
open SmallMachineRegular SmallMachineFiveArithmetic Cone HeadRate HeadCount

variable {R : Rel} {reward : ℕ → ℕ} {x r B S g : ℕ} {α E : ℝ}

/-- The score estimates on a single crossing band, before rational
approximation. Width includes the leading digit. -/
structure RealTest (R : Rel) (reward : ℕ → ℕ) (r B S x g : ℕ) (α E : ℝ) : Prop where
  source : Good R reward x
  upper : (envelope R reward x : ℝ) ≤ α * width x + E
  positive : 0 < α
  nonneg : 0 ≤ E
  margin : 2 * E < α * g
  large : S + r + width B < width (atTime x S)
  lower : ∀ k, k < r → Good R reward (atTime x (S+k)) →
    width x + g ≤ width (atTime x (S+k)) ∧
      α * width (atTime x (S+k)) ≤ (envelope R reward (atTime x (S+k)) : ℝ) + E

/-- Only the initial width and the gain enter the choice of denominator.
There is no dependence on the number or the widths of the endpoints. -/
theorem test_of_real (h : RealTest R reward r B S x g α E) :
    ∃ A d E', Test R reward r B S x A d E' g := by
  have hα := h.positive
  have hpos := h.nonneg
  have hgap : 0 < α * g - 2 * E := sub_pos.mpr h.margin
  obtain ⟨d, hd⟩ := exists_nat_gt (((g : ℝ) + 2 * (width x + 1 : ℝ)) / (α * g - 2 * E))
  have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  let A := ⌊(d : ℝ) * α⌋₊
  let E' := ⌈(d : ℝ) * E + width x⌉₊
  have hA : (A : ℝ) ≤ d * α := Nat.floor_le (by positivity)
  have hA' : (d : ℝ) * α ≤ (A : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hE : (d : ℝ) * E + width x ≤ E' := Nat.le_ceil _
  have hE' : (E' : ℝ) < (d : ℝ) * E + width x + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  refine ⟨A,d,E',h.source,?_,Or.inr ?_,h.large,?_⟩
  · have hs := mul_le_mul_of_nonneg_left h.upper hd0
    have hr := mul_le_mul_of_nonneg_right hA' (Nat.cast_nonneg (α := ℝ) (width x))
    have goal : (d : ℝ) * envelope R reward x ≤ (A : ℝ) * width x + E' := by
      linarith only [hs,hr,hE]
    exact_mod_cast goal
  · have hr := mul_le_mul_of_nonneg_right hA' (Nat.cast_nonneg (α := ℝ) g)
    have goal : 2 * (E' : ℝ) < (A : ℝ) * g := by
      linarith only [hr,hE',(div_lt_iff₀ hgap).mp hd]
    exact_mod_cast goal
  · intro k hk good
    obtain ⟨sz,lo⟩ := h.lower k hk good
    refine ⟨sz,?_⟩
    have hs := mul_le_mul_of_nonneg_left lo hd0
    have hr := mul_le_mul_of_nonneg_right hA
      (Nat.cast_nonneg (α := ℝ) (width (atTime x (S+k))))
    have goal : (A : ℝ) * width (atTime x (S+k)) ≤
        (d : ℝ) * envelope R reward (atTime x (S+k)) + E' := by
      linarith only [hr,hs,hE,Nat.cast_nonneg (α := ℝ) (width x)]
    exact_mod_cast goal

/-- Real-valued version of the remaining estimate. -/
def RealEstimate (r B : ℕ) : Prop :=
  ∀ (R : Rel) (p : Bin) (ne : p ≠ []),
    Profile (Good R (copies p ne)) (envelope R (copies p ne)) →
    ∃ S x g α E, 0 < S ∧ RealTest R (copies p ne) r B S x g α E

theorem rate_of_real (est : RealEstimate r B) : RateEstimate r B := by
  intro R p ne profile
  obtain ⟨S,x,g,α,E,start,h⟩ := est R p ne profile
  obtain ⟨A,d,E',test⟩ := test_of_real h
  exact ⟨S,x,A,d,E',g,start,test⟩

theorem barrier_of_real (est : RealEstimate r B)
    (rat : Rational R) (wf : WellFounded (Edge R)) (tr : Trans R) :
    ¬DelayedAbove (rule false) R r B :=
  barrier_of_estimate (rate_of_real est) rat wf tr


open Collatz.Arctic in
/-- The tolerance can be chosen before the additive constants are known.
A positive source pattern count rules out zero rate. Lengths here are the
actual lengths used by the arctic estimates, omitting the leading one. -/
theorem window_endgame {C₁ κ η L : ℝ}
    (hα : 0 ≤ α) (hC : 0 ≤ C₁) (hκ : 0 < κ) (hη : 0 < η) (hL : 0 < L) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ Cu Cl : ℝ, ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ {R : Rel} {reward : ℕ → ℕ} {r B S x : ℕ},
    Good R reward x →
    S + r + width B < width (atTime x S) →
    κ * k ≤ (reward x : ℝ) →
    (lenT x : ℝ) ≤ L * k →
    (envelope R reward x : ℝ) ≤ (α + C₁ * ε) * lenT x + Cu →
    (∀ i, i < r → Good R reward (atTime x (S+i)) →
      (lenT x : ℝ) + η * k ≤ lenT (atTime x (S+i)) ∧
      (lenT (atTime x (S+i)) : ℝ) ≤ L * k ∧
      (α - ε) * lenT (atTime x (S+i)) - Cl ≤ (envelope R reward (atTime x (S+i)) : ℝ)) →
    ∃ g E, RealTest R reward r B S x g α E := by
  let ρ := if 0 < α then α * η else κ
  have hρ : 0 < ρ := by
    unfold ρ
    split
    · exact mul_pos (by assumption) hη
    · exact hκ
  have hD : 0 < 4 * (C₁ + 1) * L := by positivity
  refine ⟨ρ / (4 * (C₁ + 1) * L), div_pos hρ hD, ?_⟩
  intro ε hε hε₀ Cu Cl
  have he := (le_div_iff₀ hD).mp hε₀
  let M := |Cu| + |Cl| + α
  have hM : 0 ≤ M := by unfold M; positivity
  have hU : Cu ≤ M := by unfold M; linarith [le_abs_self Cu,abs_nonneg Cl]
  have hLo : Cl + α ≤ M := by unfold M; linarith [abs_nonneg Cu,le_abs_self Cl]
  obtain ⟨k₀,hk₀⟩ := exists_nat_gt (4 * M / ρ)
  refine ⟨k₀,?_⟩
  intro k hk R reward r B S x good large many size upper lower
  have hk' : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
  have hMk := (div_lt_iff₀ hρ).mp (lt_of_lt_of_le hk₀ hk')
  let E := (C₁ + 1) * ε * (L * k) + M
  have hE : 0 ≤ E := by unfold E; positivity
  have margin : 2 * E < ρ * k := by
    unfold E
    linarith only [hMk,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg k)]
  have up : (envelope R reward x : ℝ) ≤ α * width x + E := by
    have h := mul_le_mul_of_nonneg_left size (mul_nonneg hC hε.le)
    have ht : 0 ≤ ε * (L * k) := by positivity
    rw [width_lenT good.1]
    push_cast
    unfold E
    linarith only [upper,h,hU,ht,hα]
  have pos : 0 < α := by
    by_contra hn
    have hz := le_antisymm (le_of_not_gt hn) hα
    have hρk : ρ = κ := by simp [ρ,hn]
    rw [hρk] at margin
    rw [hz,zero_mul,zero_add] at up
    have dom : (reward x : ℝ) ≤ envelope R reward x := by exact_mod_cast dominates good
    linarith only [margin,up,dom,many,hE]
  refine ⟨⌈η * k⌉₊,E,good,up,pos,hE,?_,large,?_⟩
  · have hρk : ρ = α * η := by simp [ρ,pos]
    rw [hρk,mul_assoc] at margin
    exact lt_of_lt_of_le margin (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hα)
  intro i hi good'
  obtain ⟨gain,bound,lo⟩ := lower i hi good'
  constructor
  · have hs : lenT x ≤ lenT (atTime x (S+i)) := by
      have hh : (lenT x : ℝ) ≤ lenT (atTime x (S+i)) := by
        linarith only [gain, mul_nonneg hη.le (Nat.cast_nonneg k)]
      exact_mod_cast hh
    have hh : η * k ≤ ((lenT (atTime x (S+i)) - lenT x : ℕ) : ℝ) := by
      rw [Nat.cast_sub hs]
      linarith only [gain]
    have := Nat.ceil_le.mpr hh
    rw [width_lenT good.1,width_lenT good'.1]
    omega
  · have h := mul_le_mul_of_nonneg_left bound hε.le
    have ht : 0 ≤ C₁ * ε * (L * k) := by positivity
    rw [width_lenT good'.1]
    push_cast
    unfold E
    linarith only [lo,h,hLo,ht]

end SmallMachineRank.Heads
