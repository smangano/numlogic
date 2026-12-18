import CollatzRunDescent

/-!
# Two-block odd-count certificates for descent

A block can pass its odd count to the next block. The combined count
can certify a strict drop below the *original* seed, even when the
first block contained only rising steps.
-/

namespace CollatzBlockHandoffBudget

open CollatzDescent CollatzRunDescent

private theorem odd_step_bound (n : Nat) (large : 32 ≤ n) (odd : n % 2 ≠ 0) :
    32 * (step n)^5 < 256 * n^5 := by
  have linear : 64 * step n ≤ 97 * n := by
    simp only [step, if_neg odd]
    omega
  have upper := Nat.pow_le_pow_left linear 5
  rw [Nat.mul_pow, Nat.mul_pow] at upper
  have pos : 0 < n^5 := Nat.pow_pos (by omega)
  -- (97/32)^5 < 2^8, so the integer coefficients give a strict inequality.
  simp only [Nat.reducePow] at upper
  omega

private theorem even_step_bound (n : Nat) (even : n % 2 = 0) :
    32 * (step n)^5 = n^5 := by
  have h : 2 * step n = n := by simp only [step, if_pos even]; omega
  have := congrArg (fun x : Nat => x^5) h
  simpa [Nat.mul_pow] using this

private theorem segment_bound (n t : Nat)
    (large : ∀ i < t, 32 ≤ iterate n i) :
    32^t * (iterate n t)^5 ≤ 256^(oddCount n t) * n^5 := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    have tail := ih (step n) (fun i hi => large (i+1) (by omega))
    have here : 32 ≤ n := large 0 (by omega)
    rw [iterate_succ, oddCount_succ, Nat.pow_succ]
    by_cases even : n % 2 = 0
    · rw [if_pos even, Nat.zero_add]
      calc
        _ = 32 * (32^t * (iterate (step n) t)^5) := by ac_rfl
        _ ≤ 32 * (256^(oddCount (step n) t) * (step n)^5) :=
          Nat.mul_le_mul_left _ tail
        _ = 256^(oddCount (step n) t) * n^5 := by
          rw [← even_step_bound n even]; ac_rfl
    · rw [if_neg even, Nat.pow_add, Nat.pow_one]
      calc
        _ = 32 * (32^t * (iterate (step n) t)^5) := by ac_rfl
        _ ≤ 32 * (256^(oddCount (step n) t) * (step n)^5) :=
          Nat.mul_le_mul_left _ tail
        _ = 256^(oddCount (step n) t) * (32 * (step n)^5) := by ac_rfl
        _ ≤ 256^(oddCount (step n) t) * (256 * n^5) :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt (odd_step_bound n here even))
        _ = _ := by ac_rfl

/-- At a seed at least 32, odd density at most 5/8 across a nonempty
prefix guarantees a drop somewhere in that prefix. -/
private theorem drop_of_count_large (x r : Nat) (large : 32 ≤ x) (nonempty : 0 < r)
    (budget : 8 * oddCount x r ≤ 5 * r) :
    ∃ i, 0 < i ∧ i ≤ r ∧ iterate x i < x := by
  cases r with
  | zero => omega
  | succ t =>
    by_cases even : x % 2 = 0
    · refine ⟨1, by decide, by omega, ?_⟩
      simp only [iterate_succ, iterate_zero, step, if_pos even]
      omega
    · apply Classical.byContradiction
      intro failure
      have above (i : Nat) (hi : i ≤ t+1) : x ≤ iterate x i := by
        by_cases h : i = 0
        · subst i; simp
        · exact Nat.le_of_not_lt (fun below => failure ⟨i, by omega, hi, below⟩)
      have tail := segment_bound (step x) t
        (fun i hi => Nat.le_trans large (above (i+1) (by omega)))
      have strict : 32^(t+1) * (iterate x (t+1))^5 <
          256^(oddCount x (t+1)) * x^5 := by
        rw [iterate_succ, oddCount_succ, if_neg even, Nat.pow_succ 32,
          Nat.pow_add, Nat.pow_one]
        calc
          _ = 32 * (32^t * (iterate (step x) t)^5) := by ac_rfl
          _ ≤ 32 * (256^(oddCount (step x) t) * (step x)^5) :=
            Nat.mul_le_mul_left _ tail
          _ = 256^(oddCount (step x) t) * (32 * (step x)^5) := by ac_rfl
          _ < 256^(oddCount (step x) t) * (256 * x^5) :=
            Nat.mul_lt_mul_of_pos_left (odd_step_bound x large even) (Nat.pow_pos (by decide))
          _ = _ := by ac_rfl
      have factors : 256^(oddCount x (t+1)) ≤ 32^(t+1) := by
        change (2^8)^(oddCount x (t+1)) ≤ (2^5)^(t+1)
        rw [← Nat.pow_mul, ← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) budget
      exact (Nat.not_lt_of_ge (Nat.mul_le_mul factors
        (Nat.pow_le_pow_left (above _ (Nat.le_refl _)) 5))) strict

-- All seeds 2 through 31 have a first drop in at most 59 steps.
-- The finite certificate checks both that drop and the odd counts of
-- every strictly earlier nonempty prefix; the kernel evaluates it.
private def smallDrop (x : Nat) : Nat :=
  ((List.range 60).find? (fun i => decide (iterate x i < x))).getD 60

private theorem small_table : ∀ n : Fin 32, 1 < n.val →
    0 < smallDrop n.val ∧ iterate n.val (smallDrop n.val) < n.val ∧
    ∀ j : Fin (smallDrop n.val), 0 < j.val → 5*j.val < 8*oddCount n.val j.val := by
  decide

/-- For every positive seed above one, odd density at most 5/8 in a
nonempty prefix guarantees a strict drop somewhere in the prefix. -/
theorem drop_of_count (x r : Nat) (start : 1 < x) (nonempty : 0 < r)
    (budget : 8 * oddCount x r ≤ 5 * r) :
    ∃ i, 0 < i ∧ i ≤ r ∧ iterate x i < x := by
  by_cases large : 32 ≤ x
  · exact drop_of_count_large x r large nonempty budget
  · obtain ⟨pos, down, before⟩ := small_table ⟨x, by omega⟩ start
    by_cases found : smallDrop x ≤ r
    · exact ⟨smallDrop x, pos, found, down⟩
    · have many := before ⟨r, show r < smallDrop x from Nat.lt_of_not_ge found⟩ nonempty
      exact False.elim ((Nat.not_lt_of_ge budget) many)

/-- The first block hands its odd count to the next block on the same orbit. -/
theorem two_block_drop (x t h : Nat) (start : 1 < x) (nonempty : 0 < t+h)
    (budget : 8 * (oddCount x t + oddCount (iterate x t) h) ≤ 5 * (t+h)) :
    ∃ i, 0 < i ∧ i ≤ t+h ∧ iterate x i < x := by
  apply drop_of_count x (t+h) start nonempty
  simpa only [oddCount_add_steps] using budget

/-- After any first t steps, at most half odd inputs over the next 3t
steps force descent below the original x by clock 4t. -/
theorem drop_after_balanced_second_block (x t : Nat) (start : 1 < x)
    (nonempty : 0 < t) (balanced : 2 * oddCount (iterate x t) (3*t) ≤ 3*t) :
    ∃ i, 0 < i ∧ i ≤ 4*t ∧ iterate x i < x := by
  have cap := oddCount_le x t
  have h := two_block_drop x t (3*t) start (by omega) (by omega)
  simpa only [show t + 3*t = 4*t by omega] using h

/-- Both first inputs from 39 are odd. Exactly three of the next six are odd.
The first strict drop is at clock eight, with margin 1 + 13*q on every lift. -/
theorem two_then_six (q : Nat) :
    iterate (39 + 256*q) 8 = 38 + 243*q ∧
    (∀ i < 8, 39 + 256*q ≤ iterate (39 + 256*q) i) := by
  constructor
  · have h := iterate_add_pow_mul 39 q 8
    have value : iterate 39 8 = 38 := by decide
    have odds : oddCount 39 8 = 5 := by decide
    simpa only [value, odds] using h
  · intro i hi
    have before : ∀ j : Fin 8, 39 ≤ iterate 39 j.val ∧
        2^j.val ≤ 3^(oddCount 39 j.val) := by decide
    obtain ⟨base, slope⟩ := before ⟨i, hi⟩
    have pow : 2^i * 2^(8-i) = 256 := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hi)]
    have h := iterate_add_pow_mul 39 (2^(8-i)*q) i
    rw [← Nat.mul_assoc, pow] at h
    rw [h, ← pow, Nat.mul_assoc]
    exact Nat.add_le_add base (Nat.mul_le_mul_right _ slope)

end CollatzBlockHandoffBudget
