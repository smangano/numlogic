import CollatzMergerSignature

/-! Odd departures force an upper bound on the endpoint of every prefix of
an orbit avoiding 1. The factor uses only the verified paths from 1, 3 and 5. -/

namespace CollatzParityExclusion

open CollatzDescent CollatzRunDescent CollatzMergerSignature

private theorem odd_at_least_seven {n : Nat} (avoids : ∀ t, iterate n t ≠ 1)
    (odd : n % 2 ≠ 0) : 7 ≤ n := by
  have one : n ≠ 1 := avoids 0
  have three : n ≠ 3 := fun e => avoids 5 (e ▸ (by decide : iterate 3 5 = 1))
  have five : n ≠ 5 := fun e => avoids 4 (e ▸ (by decide : iterate 5 4 = 1))
  omega

/-- Each even shortcut halves its input. At each odd input n on an orbit
avoiding 1, n ≥ 7, so 7*(3*n+1) ≤ 22*n. -/
theorem prefix_bound (n h : Nat) (avoids : ∀ t, iterate n t ≠ 1) :
    2^h * 7^(oddCount n h) * iterate n h ≤ n * 22^(oddCount n h) := by
  induction h generalizing n with
  | zero => simp
  | succ h ih =>
    let v := step n
    let q := oddCount v h
    have tail : ∀ t, iterate v t ≠ 1 := fun t => avoids (t+1)
    have bound : 2^h * 7^q * iterate v h ≤ v * 22^q := ih v tail
    by_cases even : n % 2 = 0
    · have step_eq : 2*v = n := by simp only [v, step, if_pos even]; omega
      simp only [iterate_succ, oddCount_succ, if_pos even, Nat.zero_add, Nat.pow_succ 2]
      change 2^h * 2 * 7^q * iterate v h ≤ n * 22^q
      calc
        _ = 2 * (2^h * 7^q * iterate v h) := by ac_rfl
        _ ≤ 2 * (v * 22^q) := Nat.mul_le_mul_left _ bound
        _ = _ := by rw [← Nat.mul_assoc, step_eq]
    · have low := odd_at_least_seven avoids even
      have step_le : 14*v ≤ 22*n := by simp only [v, step, if_neg even]; omega
      simp only [iterate_succ, oddCount_succ, if_neg even, Nat.pow_succ 2]
      change 2^h * 2 * 7^(1+q) * iterate v h ≤ n * 22^(1+q)
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.pow_one]
      calc
        _ = 14 * (2^h * 7^q * iterate v h) := by
            rw [show 14 = 2*7 by decide]; ac_rfl
        _ ≤ 14 * (v * 22^q) := Nat.mul_le_mul_left _ bound
        _ = (14*v) * 22^q := by ac_rfl
        _ ≤ 22*n * 22^q := Nat.mul_le_mul_right _ step_le
        _ = _ := by ac_rfl

private theorem few_odds_contract {q k : Nat} (hk : 0 < k) (hq : q ≤ 3*k) :
    22^q < 2^(5*k) * 7^q := by
  let d := 3*k-q
  have eq : q+d = 3*k := by dsimp [d]; omega
  apply Nat.lt_of_mul_lt_mul_right (a := 7^d)
  calc
    22^q * 7^d ≤ 22^q * 22^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 22^(3*k) := by rw [← Nat.pow_add, eq]
    _ < 2^(5*k) * 7^(3*k) := by
      rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
      exact Nat.pow_lt_pow_left (by decide) (by omega)
    _ = (2^(5*k) * 7^q) * 7^d := by rw [Nat.mul_assoc, ← Nat.pow_add, eq]

/-- In every prefix of length 5k of the globally least counterexample, the
number of odd departures exceeds 3k. -/
theorem least_prefix_odds {n k : Nat} (least : LeastNonconverger n) (hk : 0 < k) :
    3*k < oddCount n (5*k) := by
  let h := 5*k
  let q := oddCount n h
  have pos_step {a : Nat} (ha : 0 < a) : 0 < step a := by
    unfold step
    split <;> omega
  have pos_iter (a t : Nat) (ha : 0 < a) : 0 < iterate a t := by
    induction t generalizing a with
    | zero => exact ha
    | succ t ih => exact ih _ (pos_step ha)
  have minimum : n ≤ iterate n h := by
    apply Classical.byContradiction
    intro lt
    obtain ⟨t, hits⟩ := least.smaller (iterate n h) (pos_iter n h least.positive) (by omega)
    exact least.avoids_one (h+t) ((iterate_add_steps n h t).trans hits)
  have bound := prefix_bound n h least.avoids_one
  have ge : 2^h * 7^q ≤ 22^q := by
    apply Nat.le_of_mul_le_mul_right (c := n) _ least.positive
    calc
      _ ≤ 2^h * 7^q * iterate n h := Nat.mul_le_mul_left _ minimum
      _ ≤ n * 22^q := bound
      _ = _ := Nat.mul_comm _ _
  change 3*k < q
  apply Classical.byContradiction
  intro fail
  exact (Nat.not_lt_of_ge ge) (few_odds_contract hk (by omega))

/-- Number of departures in the indicated residue modulo four. -/
def visitsModFour (r n : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => (if n % 4 = r then 1 else 0) + visitsModFour r (step n) h

private theorem adjacent_parities (n : Nat) :
    n % 2 + (step n) % 2 + (if n % 4 = 0 then 1 else 0) =
      1 + (if n % 4 = 3 then 1 else 0) := by
  unfold step
  split <;> split <;> split <;> omega

/-- Consecutive even departures occur at 0 modulo four, and consecutive odd
departures occur at 3 modulo four. Endpoint parities account for the boundary. -/
theorem odd_count_residue_balance (n h : Nat) :
    2 * oddCount n h + visitsModFour 0 n h + (iterate n h) % 2 =
      h + visitsModFour 3 n h + n % 2 := by
  induction h generalizing n with
  | zero => simp [visitsModFour]
  | succ h ih =>
    simp only [oddCount_succ, visitsModFour, iterate_succ]
    have localBalance := adjacent_parities n
    have tail := ih (step n)
    split <;> omega

/-- Every excess of odd over even departures forces visits to 3 modulo four,
up to one boundary step. -/
theorem odd_count_le_visits_three (n h : Nat) :
    2 * oddCount n h ≤ h + visitsModFour 3 n h + 1 := by
  have exactBalance := odd_count_residue_balance n h
  omega


/-- Every prefix of length 5k of a least counterexample visits 3 modulo 4
at least k+1 times. -/
theorem least_prefix_visits {n k : Nat} (least : LeastNonconverger n) (hk : 0 < k) :
    k < visitsModFour 3 n (5*k) := by
  have odds := least_prefix_odds least hk
  have visits := odd_count_le_visits_three n (5*k)
  omega

end CollatzParityExclusion
