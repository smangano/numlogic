import CollatzCoefficient

/-!
# Ordinary carry at a 7/13 record

Suppose the walk 13 times the odd count minus 7 times the clock ends
at a running minimum. Its height above that final minimum increases
by six on an odd step and decreases by seven on an even step.
The potential below bounds 6005 times the ordinary normalized carry
at each height. The denominator is 2^13 - 3^7.
-/

namespace CollatzTiltedCarry

open CollatzDescent CollatzRunDescent CollatzCoefficient

private def potential : Nat → Nat
  | 0 => 7463
  | 1 => 7949
  | 2 => 8597
  | 3 => 9461
  | 4 => 10613
  | 5 => 12149
  | 6 => 14197
  | 7 => 14926
  | 8 => 15898
  | 9 => 17194
  | 10 => 18922
  | 11 => 21226
  | 12 => 24298
  | h + 13 => 3 * potential h + 6005

private theorem next_period (h : Nat) :
    potential (h+13) = 3 * potential h + 6005 := by
  rw [potential]

private theorem potential_steps (h : Nat) :
    potential (h+7) ≤ 2 * potential h ∧
    3 * potential h + 6005 ≤ 2 * potential (h+6) := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases small : h < 13
    · have table : ∀ i : Fin 13,
          potential (i.val+7) ≤ 2 * potential i.val ∧
          3 * potential i.val + 6005 ≤ 2 * potential (i.val+6) := by decide
      exact table ⟨h, small⟩
    · obtain ⟨k, rfl⟩ : ∃ k, h = k+13 := ⟨h-13, by omega⟩
      obtain ⟨even, odd⟩ := ih k (by omega)
      rw [show k+13+7 = k+7+13 by omega, show k+13+6 = k+6+13 by omega,
        next_period (k+7), next_period (k+6), next_period k]
      omega

/-- At a running minimum of 13 times the odd count minus 7 times the
clock, the normalized ordinary carry is at most 7463/6005. -/
theorem tilted_record_sharp (n t : Nat)
    (record : ∀ j ≤ t, 13 * oddCount n t + 7*j ≤ 13 * oddCount n j + 7*t) :
    6005 * carry n t ≤ 7463 * 2^t := by
  let d (j : Nat) := (13 * oddCount n j + 7*t) - (13 * oddCount n t + 7*j)
  have weighted : ∀ j ≤ t, 6005 * carry n j ≤ potential (d j) * 2^j := by
    intro j hj
    induction j with
    | zero => simp [carry]
    | succ j ih =>
      have prev : j ≤ t := by omega
      have earlier := record j prev
      have later := record (j+1) hj
      have bound := ih prev
      by_cases even : iterate n j % 2 = 0
      · have count : oddCount n (j+1) = oddCount n j := by
          rw [oddCount_add_steps n j 1]
          simp [oddCount, even]
        have drop : d j = d (j+1) + 7 := by dsimp only [d]; omega
        rw [drop] at bound
        simp only [carry, stepScale, even, if_pos, Nat.one_mul, Nat.mul_zero,
          Nat.add_zero, Nat.pow_succ]
        exact Nat.le_trans bound (calc
          _ ≤ (2 * potential (d (j+1))) * 2^j :=
            Nat.mul_le_mul_right _ (potential_steps _).1
          _ = _ := by ac_rfl)
      · have bit : iterate n j % 2 = 1 := by omega
        have count : oddCount n (j+1) = oddCount n j + 1 := by
          rw [oddCount_add_steps n j 1]
          simp [oddCount, even]
        have rise : d (j+1) = d j + 6 := by dsimp only [d]; omega
        rw [carry, stepScale, if_neg even, bit, Nat.mul_one, rise, Nat.pow_succ]
        calc
          _ = 3 * (6005 * carry n j) + 6005 * 2^j := by rw [Nat.mul_add]; ac_rfl
          _ ≤ 3 * (potential (d j) * 2^j) + 6005 * 2^j :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _
          _ = (3 * potential (d j) + 6005) * 2^j := by rw [Nat.add_mul, Nat.mul_assoc]
          _ ≤ (2 * potential (d j + 6)) * 2^j :=
            Nat.mul_le_mul_right _ (potential_steps _).2
          _ = _ := by ac_rfl
  have last := weighted t (Nat.le_refl t)
  simpa only [d, Nat.sub_self, show potential 0 = 7463 by decide] using last

/-- A convenient strict bound for the ordinary carry in units of the iterate. -/
theorem tilted_record_bound (n t : Nat)
    (record : ∀ j ≤ t, 13 * oddCount n t + 7*j ≤ 13 * oddCount n j + 7*t) :
    4 * carry n t < 5 * 2^t := by
  have := tilted_record_sharp n t record
  have pos : 0 < (2:Nat)^t := Nat.pow_pos (by decide)
  omega

end CollatzTiltedCarry
