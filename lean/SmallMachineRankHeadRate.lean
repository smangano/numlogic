import SmallMachineRankHeadPattern
import SmallMachineRankHeadCount
import SmallMachineRankHeadLift

/-!
# The finite comparison at the end of the independent-head argument

A/d is a rational approximation to the minimum visible growth rate.
All errors (including rounding and the suppressed leading bit) are
absorbed in E/d. The analytic task is to produce these inequalities
on a large family of starts. This file does not assume an axiom for it.
-/

namespace SmallMachineRank.HeadRate
open SmallMachineRegular SmallMachineFiveArithmetic Cone HeadCount

variable {R : Rel} {reward : Nat → Nat} {x r B S A d E g : Nat}

/-- One finite instance of the source and endpoint estimates. For a
zero rate the source alone suffices. No endpoint estimates are needed
on the complement of the bounded domain. -/
structure Test (R : Rel) (reward : Nat → Nat) (r B S x A d E g : Nat) : Prop where
  source : Good R reward x
  upper : d * envelope R reward x ≤ A * width x + E
  margin : (A = 0 ∧ E < d * reward x) ∨ 2 * E < A * g
  large : S + r + width B < width (atTime x S)
  lower : ∀ k, k < r → Good R reward (atTime x (S+k)) →
    width x + g ≤ width (atTime x (S+k)) ∧
      A * width (atTime x (S+k)) ≤ d * envelope R reward (atTime x (S+k)) + E

theorem impossible_zero (good : Good R reward x)
    (upper : d * envelope R reward x ≤ E) (many : E < d * reward x) : False :=
  Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left d (dominates good)) upper) many

theorem test_band (test : Test R reward r B S x A d E g) :
    Band R reward r B S x := by
  have upper := test.upper
  rcases test.margin with ⟨rfl,many⟩ | gap
  · simp only [Nat.zero_mul,Nat.zero_add] at upper
    exact False.elim (impossible_zero test.source upper many)
  refine ⟨test.source,test.large,?_⟩
  intro k hk
  by_cases good : Good R reward (atTime x (S+k))
  · right
    obtain ⟨size,lower⟩ := test.lower k hk good
    have gain := Nat.mul_le_mul_left A size
    rw [Nat.mul_add] at gain
    apply Nat.lt_of_not_ge
    intro le
    have := Nat.mul_le_mul_left d le
    omega
  exact .inl good

theorem no_delay (tr : Trans R) (start : 0 < S) (test : Test R reward r B S x A d E g) :
    ¬DelayedAbove (rule false) R r B := by
  obtain ⟨good,big,band⟩ := test_band test
  exact no_delayed_of_band tr good start big band

/-- With N distinct high parts, at least ⌈N/S⌉ different misses occur.
The tests need not have the same rate approximation or error. -/
theorem count_lifts {N M : Nat} (tr : Trans R) (start : 0 < S)
    (a : Nat) (q : Fin N → Nat) (distinct : Function.Injective q)
    (tests : ∀ i, ∃ A d E g, Test R reward r B S (a + 2^S * q i) A d E g)
    (names : Fin M → Nat)
    (cover : ∀ i t, t < S → Miss R r B (atTime (a + 2^S * q i) t) →
      ∃ j, atTime (a + 2^S * q i) t = names j) :
    N ≤ S*M := by
  apply HeadCount.count (R := R) (reward := reward) (r := r) (B := B) tr start
    (fun i => a + 2^S * q i) _ (residue_injective a S q distinct) names cover
  intro i
  obtain ⟨_,_,_,_,test⟩ := tests i
  exact test_band test

end SmallMachineRank.HeadRate
