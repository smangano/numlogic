import CollatzSecondBlock
import CollatzMersenneOddBudget

/-!
# Recovering the state at a balanced record

A balanced record minimizes twice the cumulative odd count minus the
elapsed time over all prefixes so far. Equivalently, every suffix ending
there contains at most half odd inputs. At such a record the shifted
carry is strictly less than two units on the scale of the iterate.
For an odd post-crest state, that bound determines the state exactly.
-/

namespace CollatzBalancedRecord

open CollatzDescent CollatzRunDescent CollatzSecondBlock

/-- Each suffix ending at time `t` has at most as many odd as even inputs. -/
def BalancedRecord (n t : Nat) : Prop :=
  ∀ j ≤ t, 2 * oddCount n t + j ≤ 2 * oddCount n j + t

private theorem even_bound (B j d : Nat)
    (h : B * 2 ^ (d + 1) < 2 * 2 ^ j * 3 ^ (d + 1)) :
    (B + 2 ^ j) * 2 ^ d < 2 * 2 ^ (j + 1) * 3 ^ d := by
  have bound : B * 2 ^ d < 3 * (2 ^ j * 3 ^ d) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2)
    rw [Nat.pow_succ 2 d, Nat.pow_succ 3 d] at h
    calc
      _ = B * (2 ^ d * 2) := by ac_rfl
      _ < 2 * 2 ^ j * (3 ^ d * 3) := h
      _ = _ := by ac_rfl
  have extra : 2 ^ j * 2 ^ d ≤ 2 ^ j * 3 ^ d :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d)
  rw [Nat.add_mul, Nat.pow_succ 2 j]
  have scale : 2 * (2 ^ j * 2) * 3 ^ d = 4 * (2 ^ j * 3 ^ d) := by
    rw [show 4 = (2 : Nat) * 2 by decide]
    ac_rfl
  rw [scale]
  omega

private theorem odd_bound (B j d : Nat)
    (h : B * 2 ^ d < 2 * 2 ^ j * 3 ^ d) :
    3 * B * 2 ^ (d + 1) < 2 * 2 ^ (j + 1) * 3 ^ (d + 1) := by
  rw [Nat.pow_succ 2 d, Nat.pow_succ 2 j, Nat.pow_succ 3 d]
  calc
    _ = (3 * 2) * (B * 2 ^ d) := by ac_rfl
    _ < (3 * 2) * (2 * 2 ^ j * 3 ^ d) :=
      Nat.mul_lt_mul_of_pos_left h (by decide)
    _ = _ := by ac_rfl

/-- The shifted error at a balanced record is strictly less than two
units, independently of the time or the starting value. -/
theorem shiftedCarry_balanced_bound (n t : Nat) (record : BalancedRecord n t) :
    shiftedCarry n t < 2 * 2 ^ t := by
  let d (j : Nat) := (2 * oddCount n j + t) - (2 * oddCount n t + j)
  have weighted : ∀ j ≤ t, shiftedCarry n j * 2 ^ d j < 2 * 2 ^ j * 3 ^ d j := by
    intro j hj
    induction j with
    | zero =>
      simp only [shiftedCarry, Nat.zero_mul]
      exact Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) (Nat.pow_pos (by decide))
    | succ j ih =>
      have prev : j ≤ t := by omega
      have earlier := record j prev
      have later := record (j+1) hj
      by_cases even : iterate n j % 2 = 0
      · have count : oddCount n (j+1) = oddCount n j := by
          rw [oddCount_add_steps n j 1]
          simp [oddCount, even]
        have drop : d j = d (j+1) + 1 := by
          dsimp only [d]
          omega
        have h := ih prev
        rw [drop] at h
        rw [shiftedCarry, if_pos even]
        exact even_bound _ _ _ h
      · have count : oddCount n (j+1) = oddCount n j + 1 := by
          rw [oddCount_add_steps n j 1]
          simp [oddCount, even]
        have rise : d (j+1) = d j + 1 := by
          dsimp only [d]
          omega
        rw [shiftedCarry, if_neg even, rise]
        exact odd_bound _ _ _ (ih prev)
  have final := weighted t (Nat.le_refl t)
  simpa [d] using final

private theorem recover_odd (x m B t : Nat) (odd : x % 2 = 1)
    (eq : 2 ^ t * (x + 1) = 3 ^ m + B) (small : B < 2 * 2 ^ t) :
    x = 2 * (3 ^ m / 2 ^ (t + 1)) + 1 := by
  let q := x / 2
  have split : x = 2 * q + 1 := by dsimp [q]; omega
  have product : (q + 1) * 2 ^ (t + 1) = 3 ^ m + B := by
    rw [Nat.pow_succ, ← eq, show x + 1 = (q + 1) * 2 by omega]
    ac_rfl
  have mod3 : 3 ^ m % 2 = 1 := by
    rw [Nat.pow_mod, show 3 % 2 = 1 by decide, Nat.one_pow]
  have even : ((q + 1) * 2 ^ (t + 1)) % 2 = 0 := by
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
  have quotient : 3 ^ m / 2 ^ (t + 1) = q := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.succ_mul] at product
      have gap : B < 2 ^ (t + 1) := by rw [Nat.pow_succ, Nat.mul_comm]; exact small
      omega
    · omega
  rw [quotient]
  exact split

/-- At a balanced record, the odd iterate is recovered from the leading
power by dropping `t+1` low bits and appending a single one. -/
theorem mersenne_balanced_odd_exact (r t : Nat)
    (record : BalancedRecord (3 ^ r - 1) t)
    (odd : iterate (3 ^ r - 1) t % 2 = 1) :
    iterate (3 ^ r - 1) t =
      2 * (3 ^ (r + oddCount (3 ^ r - 1) t) / 2 ^ (t + 1)) + 1 :=
  recover_odd _ _ _ _ odd (mersenne_shifted_exact r t)
    (shiftedCarry_balanced_bound _ _ record)

/-- The last minimum of twice the odd count minus the elapsed time.
Every later prefix lies strictly above that minimum. -/
theorem exists_last_balanced_record (n T : Nat) :
    ∃ u ≤ T, BalancedRecord n u ∧
      ∀ v, u < v → v ≤ T → 2 * oddCount n u + v < 2 * oddCount n v + u := by
  induction T with
  | zero =>
    refine ⟨0, by decide, ?_, ?_⟩
    · intro j hj
      have : j = 0 := by omega
      subst j
      omega
    · intro v hv hv'
      omega
  | succ T ih =>
    obtain ⟨u, hu, record, later⟩ := ih
    by_cases newMin : 2 * oddCount n (T + 1) + u ≤ 2 * oddCount n u + (T + 1)
    · refine ⟨T + 1, Nat.le_refl _, ?_, ?_⟩
      · intro j hj
        by_cases early : j ≤ u
        · have := record j early
          omega
        · by_cases mid : j ≤ T
          · have := later j (by omega) mid
            omega
          · have : j = T + 1 := by omega
            subst j
            omega
      · intro v hv hv'
        omega
    · refine ⟨u, by omega, record, ?_⟩
      intro v hv hv'
      by_cases old : v ≤ T
      · exact later v hv old
      · have : v = T + 1 := by omega
        subst v
        omega

/-- The odd state obtained by discarding the low `u+1` bits of `3^m`
and appending a single one. -/
def oddWindow (m u : Nat) : Nat := 2 * (3 ^ m / 2 ^ (u + 1)) + 1

/-- Failure of the 55 percent count test forces a strictly positive
odd-step surplus at every prefix from the last balanced record. The
starting state of that final segment is an explicit quotient of a power
of three. The positive deficit `d` measures the drop in the parity walk
before the last record. -/
theorem failure_last_balanced_record (r : Nat) (large : 6 ≤ r)
    (failure : 11 * r < 4 * oddCount (3 ^ r - 1) (5 * r)) :
    ∃ m u L d : Nat, r ≤ m ∧ 1 ≤ u ∧ u + L = 5 * r ∧ 1 ≤ d ∧
      u + 2 * r = 2 * m + d ∧
      (∀ j, 0 < j → j ≤ L → j < 2 * oddCount (oddWindow m u) j) ∧
      15 * L + 2 * m + 15 * d < 28 * oddCount (oddWindow m u) L ∧
      m ≤ 13 * r / 4 ∧ 1 ≤ L ∧ r + 2 * d < 2 * L ∧
      BalancedRecord (3 ^ r - 1) u ∧ m = r + oddCount (3 ^ r - 1) u ∧
      iterate (3 ^ r - 1) u = oddWindow m u := by
  let n := 3 ^ r - 1
  change 11 * r < 4 * oddCount n (5 * r) at failure
  have even : n % 2 = 0 := by
    have hm : 3 ^ r % 2 = 1 := by
      rw [Nat.pow_mod, show 3 % 2 = 1 by decide, Nat.one_pow]
    dsimp only [n]
    omega
  have first : oddCount n 1 = 0 := by simp [oddCount, even]
  obtain ⟨u, upper, record, later⟩ := exists_last_balanced_record n (5 * r)
  have start : 1 ≤ u := by
    by_cases h : 1 ≤ u
    · exact h
    · have cmp := later 1 (by omega) (by omega)
      omega
  have below := record 1 start
  let L := 5 * r - u
  let d := u - 2 * oddCount n u
  let m := r + oddCount n u
  have length : u + L = 5 * r := by dsimp only [L]; omega
  have deficit : 1 ≤ d := by dsimp only [d]; omega
  have relation : u + 2 * r = 2 * m + d := by dsimp only [m, d]; omega
  have total := oddCount_add_steps n u L
  rw [length] at total
  have cost := oddCount_le (iterate n u) L
  have positive : 1 ≤ L := by omega
  have surplus : ∀ j, 0 < j → j ≤ L → j < 2 * oddCount (iterate n u) j := by
    intro j pos hj
    have strict := later (u + j) (by omega) (by omega)
    rw [oddCount_add_steps n u j] at strict
    omega
  have odd : iterate n u % 2 = 1 := by
    have s := surplus 1 (by decide) positive
    by_cases he : iterate n u % 2 = 0
    · simp [oddCount, he] at s
    · omega
  have recover : iterate n u = oddWindow m u :=
    mersenne_balanced_odd_exact r u record odd
  refine ⟨m, u, L, d, Nat.le_add_right _ _, start, length, deficit, relation,
    ?_, ?_, ?_, positive, ?_, record, rfl, recover⟩
  · rwa [← recover]
  · rw [← recover]
    dsimp only [m, d]
    omega
  · dsimp only [m]
    omega
  · dsimp only [d]
    omega

/-- A test independent of the pre-record trajectory. The assumed bound
only concerns odd windows with a strict surplus at every positive prefix.
The last record furnishes a window longer than half the exponent and
its positive deficit pays for the last 15 in the test. -/
theorem descent_of_odd_window_bound (r : Nat) (large : 6 ≤ r)
    (test : ∀ m u L : Nat, r ≤ m → 4 * m ≤ 13 * r → 1 ≤ u → 1 ≤ L →
      u + L = 5 * r → r < 2 * L →
      (∀ j, 0 < j → j ≤ L → j < 2 * oddCount (oddWindow m u) j) →
      28 * oddCount (oddWindow m u) L ≤ 15 * L + 2 * m + 15) :
    ∃ t, t ≤ 5 * r ∧ iterate (3 ^ r - 1) t < 2 ^ r - 1 := by
  apply CollatzMersenneOddBudget.descent_of_odd_budget r large
  by_cases fail : 11 * r < 4 * oddCount (3 ^ r - 1) (5 * r)
  · obtain ⟨m, u, L, d, lo, start, len, deficit, _, surplus, violation,
      hi, pos, long, _⟩ := failure_last_balanced_record r large fail
    have bound := test m u L lo (by omega) start pos len (by omega) surplus
    omega
  · omega

end CollatzBalancedRecord
