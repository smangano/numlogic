import CollatzDescent

namespace CollatzMersenneOddBudget

open CollatzDescent

/-- While all step inputs are at least 63, the odd-step numerator is at
most `190/63` times the input. Even steps divide by two exactly. -/
theorem iterate_bound_above_63 (n t : Nat)
    (high : ∀ j, j < t → 63 ≤ iterate n j) :
    2^t * 63^(oddCount n t) * iterate n t ≤ 190^(oddCount n t) * n := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    have start : 63 ≤ n := by simpa using high 0 (by omega)
    have tail : ∀ j, j < t → 63 ≤ iterate (step n) j := by
      intro j hj
      simpa only [iterate_succ] using high (j+1) (by omega)
    let s := oddCount (step n) t
    have estimate : 2^t * 63^s * iterate (step n) t ≤ 190^s * step n := ih (step n) tail
    by_cases even : n%2=0
    · have oneStep : 2*step n ≤ n := by rw [step, if_pos even]; omega
      rw [iterate_succ, oddCount_succ, if_pos even, Nat.zero_add, Nat.pow_succ 2]
      change (2^t*2)*63^s*iterate (step n) t ≤ 190^s*n
      calc
        _ = 2*(2^t*63^s*iterate (step n) t) := by ac_rfl
        _ ≤ 2*(190^s*step n) := Nat.mul_le_mul_left _ estimate
        _ = 190^s*(2*step n) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ oneStep
    · have oneStep : 126*step n ≤ 190*n := by rw [step, if_neg even]; omega
      rw [iterate_succ, oddCount_succ, if_neg even,
        Nat.pow_add 63, Nat.pow_add 190, Nat.pow_one, Nat.pow_one, Nat.pow_succ 2]
      change (2^t*2)*(63*63^s)*iterate (step n) t ≤ (190*190^s)*n
      calc
        _ = 126*(2^t*63^s*iterate (step n) t) := by
          rw [show 126 = 2*63 by decide]
          ac_rfl
        _ ≤ 126*(190^s*step n) := Nat.mul_le_mul_left _ estimate
        _ = 190^s*(126*step n) := by ac_rfl
        _ ≤ 190^s*(190*n) := Nat.mul_le_mul_left _ oneStep
        _ = _ := by ac_rfl

private theorem odd_budget_bound (r s x : Nat) (rPos : 0 < r)
    (budget : 4*s ≤ 11*r) (estimate : x*63^s ≤ 190^s*3^r) : x < 63^r := by
  let d := 11*r-4*s
  have split : 4*s+d = 11*r := by dsimp [d]; omega
  have raised : x^4*63^(4*s) ≤ 190^(4*s)*81^r := by
    have hp := Nat.pow_le_pow_left estimate 4
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm s 4, Nat.mul_comm r 4, Nat.pow_mul 3 4 r] at hp
    exact hp
  have scaled : x^4*63^(11*r) ≤ 190^(11*r)*81^r := calc
    _ = 63^d*(x^4*63^(4*s)) := by rw [← split, Nat.pow_add]; ac_rfl
    _ ≤ 63^d*(190^(4*s)*81^r) := Nat.mul_le_mul_left _ raised
    _ ≤ 190^d*(190^(4*s)*81^r) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) d)
    _ = _ := by rw [← split, Nat.pow_add]; ac_rfl
  have constant : (190^11*81:Nat)^r < (63^15)^r :=
    Nat.pow_lt_pow_left (by decide) (by omega)
  have comparison : 190^(11*r)*81^r < (63^r)^4*63^(11*r) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at constant
    rw [← Nat.pow_mul, ← Nat.pow_add, show r*4+11*r = 15*r by omega]
    exact constant
  have strict := Nat.lt_of_le_of_lt scaled comparison
  exact (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp
    (Nat.lt_of_mul_lt_mul_right strict)

private theorem scaled_mersenne_lower (r : Nat) (large : 6 ≤ r) :
    63^r ≤ 32^r*(2^r-1) := by
  have split63 : (63:Nat)^r = 63^(r-1)*63 := by
    conv => lhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.pow_succ]
  have split64 : (64:Nat)^r = 64^(r-1)*64 := by
    conv => lhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.pow_succ]
  have small : (32:Nat)^r ≤ 64^(r-1) := by
    rw [show (32:Nat) = 2^5 by decide, show (64:Nat) = 2^6 by decide,
      ← Nat.pow_mul, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have bound : (63:Nat)^r ≤ 64^(r-1)*63 := by
    rw [split63]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  have product : (32:Nat)^r*2^r = 64^r := by rw [← Nat.mul_pow]
  rw [Nat.mul_sub, Nat.mul_one, product, split64]
  omega

/-- A post-crest window with this odd-step budget contains a strict descent
below the original Mersenne start. -/
theorem descent_of_odd_budget (r : Nat) (large : 6 ≤ r)
    (budget : 4*oddCount (3^r-1) (5*r) ≤ 11*r) :
    ∃ t, t ≤ 5*r ∧ iterate (3^r-1) t < 2^r-1 := by
  by_cases drop : ∃ t, t ≤ 5*r ∧ iterate (3^r-1) t < 2^r-1
  · exact drop
  · have stays (t : Nat) (ht : t ≤ 5*r) : 2^r-1 ≤ iterate (3^r-1) t :=
      Nat.le_of_not_gt fun h => drop ⟨t, ht, h⟩
    have minStart : 63 ≤ 2^r-1 := by
      have power : 64 ≤ (2:Nat)^r := Nat.pow_le_pow_right (show 0 < 2 by decide) large
      omega
    let s := oddCount (3^r-1) (5*r)
    let x := 32^r * iterate (3^r-1) (5*r)
    have trajectory := iterate_bound_above_63 (3^r-1) (5*r)
      (fun j hj => Nat.le_trans minStart (stays j (by omega)))
    rw [Nat.pow_mul] at trajectory
    have estimate : x*63^s ≤ 190^s*3^r := by
      have arrange : x*63^s = (2^5)^(r)*63^s*iterate (3^r-1) (5*r) := by
        change (32^r*iterate (3^r-1) (5*r))*63^s = 32^r*63^s*iterate (3^r-1) (5*r)
        ac_rfl
      rw [arrange]
      exact Nat.le_trans trajectory (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have below := odd_budget_bound r s x (by omega) budget estimate
    have startBound : 32^r*(2^r-1) ≤ x := Nat.mul_le_mul_left _ (stays (5*r) (by omega))
    have above := Nat.le_trans (scaled_mersenne_lower r large) startBound
    omega

end CollatzMersenneOddBudget
