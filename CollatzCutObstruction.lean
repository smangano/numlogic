import CollatzRunDescent

/-!
# Why a uniform bound over all cuts would imply Collatz

At a least nonconverging seed every future input is at least three. The
growth needed to stay above the seed forces an odd surplus on every prefix.
The leading-digit hypothesis lets us test that same seed at arbitrarily
large powers of three, regardless of whether a crest can reach the cut.
-/

namespace CollatzCutObstruction

open CollatzDescent CollatzRunDescent

private theorem growth (n j : Nat) (high : ∀ t ≤ j, 3 ≤ iterate n t) :
    2^j * 3^(oddCount n j) * iterate n j ≤ 10^(oddCount n j) * n := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    have start : 3 ≤ n := high 0 (by omega)
    have tail := ih (step n) (fun t ht => high (t+1) (by omega))
    let b := oddCount (step n) j
    rw [iterate_succ, oddCount_succ, Nat.pow_succ 2]
    by_cases even : n % 2 = 0
    · have h : 2 * step n ≤ n := by rw [step, if_pos even]; omega
      rw [if_pos even, Nat.zero_add]
      calc
        _ = 2 * (2^j * 3^b * iterate (step n) j) := by dsimp [b]; ac_rfl
        _ ≤ 2 * (10^b * step n) := Nat.mul_le_mul_left _ tail
        _ = 10^b * (2 * step n) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ h
    · have h : 6 * step n ≤ 10 * n := by rw [step, if_neg even]; omega
      rw [if_neg even, Nat.pow_add 3, Nat.pow_add 10, Nat.pow_one, Nat.pow_one]
      calc
        _ = 6 * (2^j * 3^b * iterate (step n) j) := by
          dsimp [b]
          rw [show 6 = 2 * 3 by decide]
          ac_rfl
        _ ≤ 6 * (10^b * step n) := Nat.mul_le_mul_left _ tail
        _ = 10^b * (6 * step n) := by ac_rfl
        _ ≤ 10^b * (10 * n) := Nat.mul_le_mul_left _ h
        _ = _ := by dsimp [b]; ac_rfl

/-- The inequality (10/3)^4 < 2^7 gives a strict odd surplus. -/
theorem odd_surplus_prefix (n j : Nat) (large : 3 ≤ n)
    (stays : ∀ t ≤ j, n ≤ iterate n t) (hj : 0 < j) : 4*j < 7*oddCount n j := by
  let b := oddCount n j
  have estimate : 2^j * 3^b ≤ 10^b :=
    Nat.le_of_mul_le_mul_right
      (Nat.le_trans (Nat.mul_le_mul_left _ (stays j (Nat.le_refl _)))
        (growth n j (fun t ht => Nat.le_trans large (stays t ht)))) (by omega)
  have positive : b ≠ 0 := by
    intro zero
    simp only [zero, Nat.pow_zero, Nat.mul_one] at estimate
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hj
    omega
  have fourth := Nat.pow_le_pow_left estimate 4
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm j 4, Nat.mul_comm b 4, Nat.pow_mul 10] at fourth
  have strict := Nat.lt_of_le_of_lt fourth
    (Nat.pow_lt_pow_left (by decide : (10:Nat)^4 < 2^7 * 3^4) positive)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at strict
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_mul_lt_mul_right strict)

theorem odd_surplus (n : Nat) (large : 3 ≤ n) (stays : ∀ t, n ≤ iterate n t)
    (j : Nat) (hj : 0 < j) : 4*j < 7*oddCount n j :=
  odd_surplus_prefix n j large (fun t _ => stays t) hj

/-- An arbitrarily large but *fixed* cap on the numerical cut value.
The exponent cutoff can depend on the cap. Only the endpoint is tested. -/
def BoundedCutTests : Prop :=
  ∀ A : Nat, ∃ M : Nat, ∀ m u : Nat, M ≤ m → 1 ≤ u →
    let z := 2 * (3^m / 2^(u+1)) + 1
    z ≤ A →
    (∀ j : Nat, 0 < j → j ≤ 5*m → j < 2 * oddCount z j) →
    28 * oddCount z (5*m) ≤ 15 * (5*m) + 2*m + 15

/-- It suffices to obtain a single successful endpoint test for each odd seed. -/
theorem convergence_of_one_test
    (test : ∀ a : Nat, 0 < a → ∃ m : Nat, 6 ≤ m ∧
      ((∀ j, 0 < j → j ≤ 5*m → j < 2 * oddCount (2*a+1) j) →
        28 * oddCount (2*a+1) (5*m) ≤ 15 * (5*m) + 5*m))
    (n : Nat) (hn : 0 < n) : ∃ t, iterate n t = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases one : n = 1
    · exact ⟨0, one⟩
    by_cases drop : ∃ t, iterate n t < n
    · obtain ⟨t, smaller⟩ := drop
      have pos : ∀ k z : Nat, 0 < z → 0 < iterate z k := by
        intro k
        induction k with
        | zero => simp
        | succ k hk =>
          intro z hz
          apply hk (step z)
          unfold step
          split <;> omega
      obtain ⟨k, done⟩ := ih _ smaller (pos t n hn)
      exact ⟨t+k, (iterate_add_steps n t k).trans done⟩
    have stays (t : Nat) : n ≤ iterate n t :=
      Nat.le_of_not_gt (fun h => drop ⟨t, h⟩)
    have odd : n % 2 ≠ 0 := by
      intro even
      have h : n ≤ step n := stays 1
      rw [step, if_pos even] at h
      omega
    have surplus := odd_surplus n (by omega) stays
    obtain ⟨m, hm, check⟩ := test (n/2) (by omega)
    rw [show 2 * (n / 2) + 1 = n by omega] at check
    have limit := check (fun j hj _ => by have := surplus j hj; omega)
    have := surplus (5*m) (by omega)
    omega

theorem convergence_of_bounded_cut_tests
    (hit : ∀ a M : Nat, 0 < a → ∃ m u : Nat, M ≤ m ∧ 1 ≤ u ∧ 3^m / 2^(u+1) = a)
    (bound : BoundedCutTests) (n : Nat) (hn : 0 < n) : ∃ t, iterate n t = 1 := by
  apply convergence_of_one_test _ n hn
  intro a ha
  obtain ⟨M, testAt⟩ := bound (2*a+1)
  obtain ⟨m, u, hm, hu, cut⟩ := hit a (M+6) ha
  have test := testAt m u (by omega) hu
  dsimp only at test
  rw [cut] at test
  refine ⟨m, by omega, fun hpre => ?_⟩
  have := test (Nat.le_refl _) hpre
  omega

private theorem ones_cycle (j : Nat) : 2 * oddCount 1 j ≤ j + 1 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 => decide
    | 1 => decide
    | k + 2 =>
      have prior := ih k (by omega)
      have h : oddCount 1 (k+2) = 1 + oddCount 1 k := by
        rw [Nat.add_comm k 2, oddCount_add_steps]
        rfl
      omega

/-- Convergence makes the endpoint score eventually small on each finite
set of seeds. Once at one, every two steps contribute one odd input. -/
theorem bounded_cut_tests_of_convergence
    (all : ∀ n : Nat, 0 < n → ∃ t, iterate n t = 1) : BoundedCutTests := by
  have uniform (A : Nat) : ∃ H, ∀ n, 0 < n → n ≤ A → ∃ j ≤ H, iterate n j = 1 := by
    induction A with
    | zero => exact ⟨0, fun n hn le => False.elim (by omega)⟩
    | succ A ih =>
      obtain ⟨H, small⟩ := ih
      obtain ⟨t, hit⟩ := all (A+1) (by omega)
      refine ⟨H+t, ?_⟩
      intro n hn le
      by_cases last : n = A+1
      · exact ⟨t, by omega, by rwa [last]⟩
      obtain ⟨j, hj, eq⟩ := small n hn (by omega)
      exact ⟨j, by omega, eq⟩
  intro A
  obtain ⟨H, small⟩ := uniform A
  refine ⟨2*H, ?_⟩
  intro m u hm _ z hz _
  obtain ⟨j, hj, hit⟩ := small z (by dsimp [z]; omega) hz
  obtain ⟨k, split⟩ := Nat.exists_eq_add_of_le (show j ≤ 5*m by omega)
  have count := oddCount_add_steps z j k
  rw [← split, hit] at count
  have := oddCount_le z j
  have := ones_cycle k
  omega

end CollatzCutObstruction
