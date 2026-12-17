import AffineWindows
import Endpoint
import SmallMachineRankHeadBuffer
import SmallMachineRankHeadCount

/-!
# Matching the arctic block model to actual orbit points

The input, from the low end, consists of a fixed suffix, an affine
field, a buffer, the free bits, and the header. A single choice of
buffer makes all the endpoint formulas hold simultaneously for every
choice of the free bits.
-/

namespace Collatz.Arctic.Heads

open SmallMachineRank.HeadCount SmallMachineFiveArithmetic
open CollatzDescent SmallMachineRankHeadLift

private lemma iter_eq (x t : ℕ) : CollatzDescent.iterate x t = T^[t] x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [iterate_succ, ih]; rfl

private lemma atTime_eq (x t : ℕ) : atTime x t = CollatzDescent.iterate x t := by
  rw [iter_eq]
  have rule_eq : rule false = T := by
    funext y
    by_cases even : y % 2 = 0
    · simp [rule,T,even]
    rw [show y = 2*(y/2)+1 by omega, shortcut]
    unfold T
    split <;> omega
  unfold atTime
  rw [rule_eq]
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.repeat, ih, Function.iterate_succ_apply']

/-- The orbit in the ranking definitions agrees with Nashida's shortcut map. -/
theorem atTime_shortcut (x t : ℕ) : atTime x t = T^[t] x :=
  (atTime_eq x t).trans (iter_eq x t)

/-- The number of odd steps is fixed by the slope of the full lift.
Compare the two affine identities at high parts zero and one. -/
theorem oddCount_terras (σ : List Bool) : oddCount (terrasR σ) σ.length = terrasA σ := by
  have zero := terras_iter σ 0
  simp only [Nat.mul_zero,Nat.add_zero] at zero
  have one := iterate_add_pow_mul (terrasR σ) 1 σ.length
  rw [iter_eq, terras_iter,iter_eq,zero,Nat.mul_one,Nat.mul_one] at one
  exact (Nat.pow_right_inj (by decide : 1 < 3)).mp (Nat.add_left_cancel one.symm)

private lemma join_lt {x n y m : ℕ} (hx : x < 2^n) (hy : y < 2^m) :
    x + 2^n*y < 2^(n+m) := by
  have h := Nat.mul_le_mul_left (2^n) (Nat.succ_le_of_lt hy)
  rw [Nat.mul_succ] at h
  rw [Nat.pow_add]
  omega

theorem orbit (g c p F τ : ℕ) (hc : c < 2^g) (hp : p < 2^g) (β : List Bool) :
    let s₀ := oddCount c g
    let z₀ := CollatzDescent.iterate c g
    let h := field s₀ z₀ β
    let m := (parityOf β).length
    let s := terrasA (parityOf β)
    ∃ d < 2^g, ∃ e : ℕ → ℕ, ∀ j ≤ g,
      let Q := 3^(s₀+s+oddCount p j)
      e j < Q ∧ ∀ v : ℕ, atTime (c+2^g*(h+2^m*(d+2^g*(τ*2^F+v)))) (g+m+j) =
        finish F τ (e j) Q (CollatzDescent.iterate p j % 2^(g-j)) (g-j) v := by
  intro s₀ z₀ h m s
  have mid : CollatzDescent.iterate (c + 2^g*h) g % 2^m = terrasR (parityOf β) := by
    rw [iterate_add_pow_mul]
    exact field_spec s₀ z₀ β
  have short := join_lt hc (show h < 2^m from field_lt s₀ z₀ β)
  obtain ⟨d,hd,hit⟩ := steer short hp
  let x := c + 2^g*h + 2^(g+m)*d
  have count : oddCount x (g+m) = s₀ + s := by
    have a := (steered_lifts mid d).2.2.1
    rw [oddCount_add_pow_mul c h g, oddCount_terras] at a
    exact a
  have all (j : ℕ) (hj : j ≤ g) :
      ∃ e < 3^(s₀+s+oddCount p j), ∀ v : ℕ,
        atTime (c+2^g*(h+2^m*(d+2^g*(τ*2^F+v)))) (g+m+j) =
          finish F τ e (3^(s₀+s+oddCount p j)) (CollatzDescent.iterate p j % 2^(g-j)) (g-j) v := by
    obtain ⟨e,he,lift⟩ := buffered_endpoints (join_lt short hd) hit j hj
    rw [show oddCount (c + 2^g*h + 2^(g+m)*d) (g+m) = _ from count] at he lift
    refine ⟨e,he,?_⟩
    intro v
    have eq : c+2^g*(h+2^m*(d+2^g*(τ*2^F+v))) = x+2^(g+m+g)*(τ*2^F+v) := by
      unfold x
      simp only [pow_add]
      ring
    rw [atTime_eq, eq]
    exact (lift (τ*2^F+v)).1
  let e (j : ℕ) := if hj : j ≤ g then Classical.choose (all j hj) else 0
  refine ⟨d,hd,e,?_⟩
  intro j hj
  dsimp only [e]
  rw [dite_eq_left hj]
  exact Classical.choose_spec (all j hj)

end Collatz.Arctic.Heads
