import CollatzCutObstruction

/-!
A return at odd density at most 7/13, with no time limit and for every
positive seed greater than one, is equivalent to Collatz. Requiring it
within the seed's own bit length instead fails in every width ≥ 2.
Run with CollatzCutObstruction and its imports on LEAN_PATH.
-/

namespace CollatzUniversalReturn

open CollatzDescent CollatzRunDescent CollatzCutObstruction

theorem unrestricted_return_iff_collatz :
    (∀ n : Nat, 1 < n → ∃ j, 0 < j ∧ 13 * oddCount n j ≤ 7 * j) ↔
    (∀ n : Nat, 0 < n → ∃ t, iterate n t = 1) := by
  constructor
  · intro ret n hn
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases one : n = 1
      · exact ⟨0, one⟩
      have descent : ∃ t, iterate n t < n := by
        by_cases drop : ∃ t, iterate n t < n
        · exact drop
        have stays (t : Nat) : n ≤ iterate n t :=
          Nat.le_of_not_gt fun h => drop ⟨t, h⟩
        have large : 3 ≤ n := by
          have bound : n ≤ step n := stays 1
          unfold step at bound
          split at bound <;> omega
        obtain ⟨j, pos, low⟩ := ret n (by omega)
        have := odd_surplus n large stays j pos
        omega
      obtain ⟨t, drop⟩ := descent
      have pos : ∀ m u, 0 < m → 0 < iterate m u := by
        intro m u
        induction u generalizing m with
        | zero => simp
        | succ u hi =>
          intro hm
          apply hi (step m)
          unfold step
          split <;> omega
      obtain ⟨s, hit⟩ := ih _ drop (pos n t hn)
      exact ⟨t+s, (iterate_add_steps n t s).trans hit⟩
  · intro all n hn
    obtain ⟨t, hit⟩ := all n (by omega)
    have cycle (q : Nat) : oddCount 1 (2*q) = q := by
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [Nat.mul_succ, Nat.add_comm, oddCount_add_steps]
        change 1 + oddCount 1 (2*q) = q+1
        omega
    refine ⟨t+2*(6*t+1), by omega, ?_⟩
    rw [oddCount_add_steps, hit, cycle]
    have := oddCount_le n t
    omega

/-- For any width w ≥ 2 the w-bit number 2^w−1 breaks the width deadline. -/
theorem width_obstruction (w : Nat) (large : 2 ≤ w) :
    (2^w-1 : Nat).log2+1 = w ∧
    ∀ j : Nat, 0 < j → j ≤ w → 7*j < 13*oddCount (2^w-1) j := by
  have pos : 2^2 ≤ (2:Nat)^w := Nat.pow_le_pow_right (by decide) large
  constructor
  · have below : 2^w-1 < 2^w := by omega
    have hi := (Nat.log2_lt (by omega : 2^w-1 ≠ 0)).mpr below
    have lo := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (show 2^w ≤ 2^((2^w-1 : Nat).log2+1) from
        by have h : 2^w-1 < 2^((2^w-1 : Nat).log2+1) := Nat.lt_log2_self; omega)
    omega
  · intro j pos le
    have all : oddCount (2^w-1) w = w := by
      simpa only [Nat.mul_one] using oddCount_two_pow_mul_sub_one 1 w (by decide)
    obtain ⟨d, eq⟩ := Nat.exists_eq_add_of_le le
    have split := oddCount_add_steps (2^w-1) j d
    rw [← eq, all] at split
    have := oddCount_le (iterate (2^w-1) j) d
    omega

end CollatzUniversalReturn
