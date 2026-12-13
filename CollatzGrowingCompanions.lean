import CollatzDensityGuards
import CollatzDigitEnvelope

/-!
# Finite comparisons for a growing list of smaller seeds

At each precision choose an index in the arithmetic progression with the
target's low bits. This guarantees equal odd counts and bounds the remaining
endpoint displacement. Independently, any balanced meeting fixes the input
quotient above the inspected bits, so an entire search can use one binary cell.
-/

namespace CollatzGrowingCompanions

open CollatzDescent CollatzDensityGuards CollatzDigitEnvelope

/-- Index and quotient in the identity
`59049 * index = offset r + 2^t * quotient`. At each new bit the index
either stays fixed or increases by one old period. -/
def fallback (r : Fin 3) : Nat → Nat × Nat
  | 0 => (1, 59049 - offset r)
  | t+1 =>
    let (j, q) := fallback r t
    if q % 2 = 0 then (j, q/2) else (j + 2^t, (q+59049)/2)

/-- The quotient stays strictly between zero and the spacing, at every precision. -/
theorem fallback_spec (r : Fin 3) (t : Nat) :
    let (j, q) := fallback r t
    0 < j ∧ j ≤ 2^t ∧ 0 < q ∧ q < 59049 ∧
      59049*j = offset r + 2^t*q := by
  induction t with
  | zero =>
    have bounds : 0 < offset r ∧ offset r < 59049 := by
      unfold offset
      have := r.isLt
      omega
    simp only [fallback, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    omega
  | succ t ih =>
    obtain ⟨j,q,hpair⟩ : ∃ j q, fallback r t = (j,q) :=
      ⟨(fallback r t).1, (fallback r t).2, rfl⟩
    simp only [hpair] at ih
    obtain ⟨hj, hjs, hq, hqs, he⟩ := ih
    simp only [fallback, hpair]
    rw [Nat.pow_succ]
    by_cases parity : q%2 = 0
    · simp only [if_pos parity]
      have hhalf : 2*(q/2)=q := by omega
      rw [Nat.mul_assoc, hhalf]
      exact ⟨hj, by omega, by omega, by omega, he⟩
    · simp only [if_neg parity]
      have hhalf : 2*((q+59049)/2)=q+59049 := by omega
      rw [Nat.mul_assoc, hhalf, Nat.mul_add, he, Nat.mul_add]
      exact ⟨by omega, by omega, by omega, by omega, by rw [Nat.mul_comm 59049 (2^t)]; omega⟩

/-- For these three remainders the fallback is strictly inside one period
as soon as the period includes sixteen residues. -/
theorem fallback_lt_period (r : Fin 3) (t : Nat) :
    (fallback r (t+4)).1 < 2^(t+4) := by
  obtain ⟨j,q,hpair⟩ : ∃ j q, fallback r (t+4) = (j,q) :=
    ⟨(fallback r (t+4)).1, (fallback r (t+4)).2, rfl⟩
  have spec := fallback_spec r (t+4)
  simp only [hpair] at spec ⊢
  obtain ⟨_,bound,_,_,he⟩ := spec
  have hr := (by decide : ∀ k : Fin 3, offset k % 16 ≠ 0) r
  by_cases eq : j=2^(t+4)
  · subst j
    have factor : 16 ∣ 2^(t+4) := ⟨2^t, by rw [Nat.pow_add, Nat.mul_comm]⟩
    have left := Nat.dvd_mul_left_of_dvd factor 59049
    have right := Nat.dvd_mul_right_of_dvd factor q
    have dv : 16 ∣ offset r := (Nat.dvd_add_left right).mp (he ▸ left)
    exact False.elim (hr (Nat.mod_eq_zero_of_dvd dv))
  · omega

/-- This guard's remaining displacement is a constant on each binary
prefix. Its order in the two paths is fixed and its size is controlled
independently of the initial value. -/
theorem fallback_continuation (x : Nat) (r : Fin 3) (t : Nat) :
    let (j,q) := fallback r t
    let n := x + offset r
    let g := x + 59049*j
    let c := 3^(oddCount n t)*q
    oddCount g t = oddCount n t ∧ iterate g t = iterate n t + c ∧
      0 < c ∧ c ≤ 59049*3^t := by
  obtain ⟨j,q,hpair⟩ : ∃ j q, fallback r t = (j,q) :=
    ⟨(fallback r t).1, (fallback r t).2, rfl⟩
  have spec := fallback_spec r t
  simp only [hpair] at spec ⊢
  obtain ⟨_,_,hq,bound,he⟩ := spec
  rw [he, ← Nat.add_assoc, oddCount_add_pow_mul, iterate_add_pow_mul]
  refine ⟨rfl, rfl, Nat.mul_pos (Nat.pow_pos (by decide)) hq, ?_⟩
  rw [Nat.mul_comm 59049]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (oddCount_le _ _)) (Nat.le_of_lt bound)

/-- The endpoint together with the odd count recovers the input's high-bit quotient. -/
theorem endpoint_quotient (n t : Nat) :
    iterate n t / 3^(oddCount n t) = n / 2^t := by
  let a := n % 2^t
  let q := n / 2^t
  have decomp : n = a + 2^t*q := (Nat.mod_add_div _ _).symm
  have bound := digit_envelope a t (Nat.mod_lt _ (Nat.two_pow_pos _))
  change iterate n t / 3^(oddCount n t) = q
  conv => lhs; rw [decomp, iterate_add_pow_mul, oddCount_add_pow_mul]
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- Balanced meetings occur strictly within one input cell of width `2^t`. -/
theorem balanced_same_cell (n g t : Nat) (same : iterate n t = iterate g t)
    (odds : oddCount n t = oddCount g t) : n / 2^t = g / 2^t := by
  rw [← endpoint_quotient n t, ← endpoint_quotient g t, same, odds]

set_option maxRecDepth 4096 in
/-- With b = 102 and r = 1 the offset j = 5 succeeds where offsets 0 and 1
miss the deadline. The two original seeds have different initial odd counts. -/
theorem example_at_64 :
    iterate 314879 10 = 6052522 ∧ iterate 109567 10 = 6318242 ∧
    iterate 6052522 63 = 425 ∧ iterate 6318242 63 = 425 ∧
    oddCount 6052522 63 = 31 ∧ oddCount 6318242 63 = 31 ∧
    (iterate 6052522 64, oddCount 6052522 64) ≠
      (iterate 6022997 64, oddCount 6022997 64) ∧
    (iterate 6052522 64, oddCount 6052522 64) ≠
      (iterate (6022997 + 59049) 64, oddCount (6022997 + 59049) 64) := by
  decide

end CollatzGrowingCompanions
