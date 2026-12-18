import CollatzRunDescent

/-!
# Affine carry and expanding parity blocks

The integer carry is the additive part of an iterate before division by
its power of two. A repeated expanding word imposes a divisibility
condition on a positive input, giving a bound for every finite repeat.

For a nonrepeating positive orbit the width occupation bound makes
`2^t * T^t(n) / 3^s` converge to a finite real value `Phi(n) >= n`.
It satisfies `Phi(T^t(n)) = (3^s/2^t) * Phi(n)`. A least-`Phi`
divergent input would therefore attain the least inverse cost
`2^t/3^s` at each of its endpoints, across all paths to that endpoint.
-/

namespace CollatzCoefficient

open CollatzDescent CollatzRunDescent

def carry (n : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => stepScale (iterate n t)*carry n t + 2^t*(iterate n t%2)

private theorem step_with_carry (x : Nat) :
    2*step x = stepScale x*x+x%2 := by
  have split := Nat.mod_add_div x 2
  by_cases even : x%2 = 0
  · simp [step, stepScale, even]
    omega
  · simp [step, stepScale, even]
    omega

private theorem one_step_scale (x : Nat) : 3^oddCount x 1 = stepScale x := by
  rw [stepScale_eq_pow]
  simp [oddCount]

/-- The carry is the exact error term in the affine multiplier. -/
theorem iterate_with_carry (n t : Nat) :
    2^t*iterate n t = 3^oddCount n t*n + carry n t := by
  induction t with
  | zero => simp [carry, oddCount]
  | succ t ih =>
    rw [iterate_add_steps n t 1, oddCount_add_steps n t 1, Nat.pow_add 3,
      one_step_scale, Nat.pow_succ, carry]
    change (2^t*2)*step (iterate n t) =
      (3^oddCount n t*stepScale (iterate n t))*n +
        (stepScale (iterate n t)*carry n t + 2^t*(iterate n t%2))
    calc
      _ = 2^t*(2*step (iterate n t)) := Nat.mul_assoc _ _ _
      _ = 2^t*(stepScale (iterate n t)*iterate n t+iterate n t%2) := by
        rw [step_with_carry]
      _ = stepScale (iterate n t)*(2^t*iterate n t)+2^t*(iterate n t%2) := by
        rw [Nat.mul_add, Nat.mul_left_comm (2^t)]
      _ = _ := by rw [ih, Nat.mul_add]; ac_rfl

/-- This is the binary congruence for the finite affine carry. -/
theorem input_plus_carry_divisible (n t : Nat) : 2^t ∣ (3^oddCount n t*n+carry n t) :=
  ⟨iterate n t, (iterate_with_carry n t).symm⟩

/-- Parity agreement gives equality of both affine coefficients. -/
theorem same_word_same_affine (x y t : Nat)
    (same : ∀ i < t, iterate x i%2 = iterate y i%2) :
    oddCount x t = oddCount y t ∧ carry x t = carry y t := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    obtain ⟨count, offset⟩ := ih (fun i hi => same i (Nat.lt_succ_of_lt hi))
    have next := same t (Nat.lt_succ_self t)
    constructor
    · rw [oddCount_add_steps x t 1, oddCount_add_steps y t 1, count]
      simp [oddCount, next]
    · rw [carry, carry, offset]
      simp [stepScale, next]

private theorem anchored_step (x y a b c : Nat) (expansion : b ≤ a)
    (endpoint : b*y = a*x+c) :
    b*((a-b)*y+c) = a*((a-b)*x+c) := by
  calc
    _ = (a-b)*(b*y)+b*c := by rw [Nat.mul_add, Nat.mul_left_comm b]
    _ = (a-b)*(a*x+c)+b*c := by rw [endpoint]
    _ = a*((a-b)*x)+(a-b+b)*c := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm (a-b)]
      ac_rfl
    _ = _ := by rw [Nat.sub_add_cancel expansion, Nat.mul_add]

/-- Any repetition of an expanding word consumes its length in bits
of the distance to the word's negative rational fixed point. -/
theorem expanding_word_repetition_divides (n p k : Nat)
    (expands : 2^p < 3^oddCount n p)
    (repeats : ∀ j < k, ∀ i < p, iterate n (p*j+i)%2 = iterate n i%2) :
    2^(p*k) ∣ ((3^oddCount n p-2^p)*n+carry n p) := by
  let a := 3^oddCount n p
  let b := 2^p
  let c := carry n p
  let track (j : Nat) := iterate n (p*j)
  have next (j : Nat) (hj : j < k) : b*track (j+1) = a*track j+c := by
    have parity (i : Nat) (hi : i < p) : iterate (track j) i%2 = iterate n i%2 := by
      dsimp [track]
      rw [← iterate_add_steps]
      exact repeats j hj i hi
    obtain ⟨count, offset⟩ := same_word_same_affine (track j) n p parity
    have formula := iterate_with_carry (track j) p
    rw [count, offset] at formula
    exact (show b*track (j+1) = 2^p*iterate (track j) p by
      dsimp [b, track]
      rw [Nat.mul_succ, iterate_add_steps]).trans formula
  have telescoped (j : Nat) (hj : j ≤ k) :
      b^j*((a-b)*track j+c) = a^j*((a-b)*n+c) := by
    induction j with
    | zero => simp [track]
    | succ j ih =>
      have link := anchored_step (track j) (track (j+1)) a b c (Nat.le_of_lt expands)
        (next j (by omega))
      calc
        _ = b^j*(b*((a-b)*track (j+1)+c)) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ = a*(b^j*((a-b)*track j+c)) := by rw [link, Nat.mul_left_comm (b^j)]
        _ = _ := by rw [ih (by omega), Nat.pow_succ]; ac_rfl
  have divides : b^k ∣ a^k*((a-b)*n+c) :=
    ⟨(a-b)*track k+c, (telescoped k (Nat.le_refl _)).symm⟩
  have coprime : Nat.Coprime (b^k) (a^k) := by
    dsimp [b, a]
    exact Nat.Coprime.pow _ _ (Nat.Coprime.pow _ _ (by decide))
  have result := coprime.dvd_of_dvd_mul_left divides
  simpa only [b, a, c, Nat.pow_mul] using result

theorem expanding_word_repetition_bound (n p k : Nat) (positive : 0 < n)
    (expands : 2^p < 3^oddCount n p)
    (repeats : ∀ j < k, ∀ i < p, iterate n (p*j+i)%2 = iterate n i%2) :
    2^(p*k) ≤ (3^oddCount n p-2^p)*n+carry n p := by
  have remainder : 0 < 3^oddCount n p-2^p := by omega
  have product := Nat.mul_pos remainder positive
  exact Nat.le_of_dvd (by omega) (expanding_word_repetition_divides n p k expands repeats)

/-- The expanding block with parity word `110` has anchor `-5`. -/
theorem repeating_one_one_zero_divides (n k : Nat)
    (repeats : ∀ j < k, ∀ i < 3, iterate n (3*j+i)%2 = iterate 3 i%2) :
    8^k ∣ n+5 := by
  by_cases empty : k = 0
  · simp [empty]
  · have first (i : Nat) (hi : i < 3) : iterate n i%2 = iterate 3 i%2 := by
      simpa using repeats 0 (by omega) i hi
    obtain ⟨count, offset⟩ := same_word_same_affine n 3 3 first
    have expands : 2^3 < 3^oddCount n 3 := by rw [count]; decide
    have necessary := expanding_word_repetition_divides n 3 k expands
      (fun j hj i hi => (repeats j hj i hi).trans (first i hi).symm)
    rw [count, offset, Nat.pow_mul] at necessary
    change 8^k ∣ 1*n+5 at necessary
    simpa only [Nat.one_mul] using necessary

/-- Once two paths share a state, extending both by the same suffix
preserves their inverse-cost comparison. -/
theorem inverse_cost_comparison_of_common_future (n m t u k : Nat)
    (merge : iterate n t = iterate m u) :
    2^u*3^oddCount n t < 2^t*3^oddCount m u ↔
      2^(u+k)*3^oddCount n (t+k) < 2^(t+k)*3^oddCount m (u+k) := by
  let c := 2^k*3^oddCount (iterate n t) k
  have left : 2^(u+k)*3^oddCount n (t+k) = c*(2^u*3^oddCount n t) := by
    rw [oddCount_add_steps, Nat.pow_add 2, Nat.pow_add 3]
    dsimp [c]
    ac_rfl
  have right : 2^(t+k)*3^oddCount m (u+k) = c*(2^t*3^oddCount m u) := by
    rw [oddCount_add_steps, ← merge, Nat.pow_add 2, Nat.pow_add 3]
    dsimp [c]
    ac_rfl
  rw [left, right]
  have positive : 0 < c := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  exact ⟨fun h => Nat.mul_lt_mul_of_pos_left h positive, Nat.lt_of_mul_lt_mul_left⟩

/-- A multiple of three can have a cheaper path to its first image.
The alternative starts below it and joins at a different clock. -/
theorem cheaper_path_after_first_step (q : Nat) :
    let n := 273+1458*q
    let m := 191+1024*q
    n%3 = 0 ∧ m < n ∧ iterate m 10 = iterate n 1 ∧
      2^10*3^oddCount n 1 < 2^1*3^oddCount m 10 := by
  dsimp only
  have shortForm : 273+1458*q = 1+2*(136+729*q) := by omega
  have longForm : 191+1024*q = 191+2^10*q := rfl
  have shortEnd : iterate (273+1458*q) 1 = 410+2187*q := by
    rw [shortForm, iterate_succ, step_one_add_two_mul, iterate_zero]
    omega
  have longEnd : iterate (191+1024*q) 10 = 410+2187*q := by
    rw [longForm, iterate_add_pow_mul,
      show iterate 191 10 = 410 by decide, show oddCount 191 10 = 7 by decide]
  have shortOdds : oddCount (273+1458*q) 1 = 1 := by
    rw [shortForm, oddCount_succ, Nat.add_mul_mod_self_left, oddCount_zero]
    decide
  have longOdds : oddCount (191+1024*q) 10 = 7 := by
    rw [longForm, oddCount_add_pow_mul]
    decide
  refine ⟨by omega, by omega, longEnd.trans shortEnd.symm, ?_⟩
  rw [shortOdds, longOdds]
  decide

def CoefficientSurvives (n w : Nat) : Prop :=
  ∀ t ≤ w, 2^t ≤ 3^oddCount n t

/-- Reading only the input bits up to a width is enough to test all
coefficient prefixes within that width. -/
theorem coefficient_survival_of_low_bits (n w : Nat) :
    CoefficientSurvives (n%2^w) w ↔ CoefficientSurvives n w := by
  unfold CoefficientSurvives
  have count (t : Nat) (early : t ≤ w) : oddCount n t = oddCount (n%2^w) t := by
    have split : n = n%2^w + 2^t*(2^(w-t)*(n/2^w)) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le early]
      exact (Nat.mod_add_div n (2^w)).symm
    exact (congrArg (oddCount · t) split).trans (oddCount_add_pow_mul _ _ _)
  constructor
  · intro low t early
    rw [count t early]
    exact low t early
  · intro all t early
    rw [← count t early]
    exact all t early

/-- Every positive depth has a positive surviving input. A proof that
all fixed positive inputs eventually leave must use their fixed
leading boundary somewhere. -/
theorem all_ones_coefficient_survives (w : Nat) : CoefficientSurvives (2^w-1) w := by
  intro t early
  have form : 2^w-1 = 2^t*2^(w-t)-1 := by rw [← Nat.pow_add, Nat.add_sub_of_le early]
  rw [form, oddCount_two_pow_mul_sub_one _ _ (Nat.pow_pos (by decide))]
  exact Nat.pow_le_pow_left (by decide) t

end CollatzCoefficient
