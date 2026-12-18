import CollatzDescent

/-!
# A one-unit perturbation with a bounded Boolean guard

At an odd input greater than one, the two choices (3n+1)/2 and
(3n−1)/2 differ by one and have opposite parity. A clean guard accepts
a known descent of the usual shortcut map, or forces the even choice
and an immediate descent in two clocks. A detected bad code forces the
odd choice, allowing an infinite strictly increasing odd orbit.

All results here are parametric in a Boolean test. No consistency or
independence premise for a particular proof system is assumed.
-/

namespace CollatzUnitGuard

open CollatzDescent

/-- Check code numbers from zero through the current bit length, inclusive. -/
def flagged (bad : Nat → Bool) (n : Nat) : Bool :=
  (List.range (n.log2 + 2)).any bad

/-- Look for a descent under the original map, including the last clock. -/
def hasDrop (n t : Nat) : Bool :=
  (List.range (t+1)).any (fun j => decide (iterate n j < n))

/-- Choose the shortcut value or its predecessor to obtain parity b. -/
private def chooseParity (n b : Nat) : Nat :=
  if step n % 2 = b then step n else step n - 1

def guarded (bad : Nat → Bool) (budget : Nat → Nat) (n : Nat) : Nat :=
  if n % 2 = 0 ∨ n = 1 then step n
  else if flagged bad n then chooseParity n 1
  else if hasDrop n (budget n) then step n
  else chooseParity n 0

def run (bad : Nat → Bool) (budget : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => n
  | t+1 => run bad budget (guarded bad budget n) t

theorem flagged_iff (bad : Nat → Bool) (n : Nat) :
    flagged bad n = true ↔ ∃ p ≤ n.log2+1, bad p = true := by
  simp only [flagged, List.any_eq_true, List.mem_range, Nat.lt_succ_iff]

theorem hasDrop_iff (n t : Nat) :
    hasDrop n t = true ↔ ∃ j ≤ t, iterate n j < n := by
  simp only [hasDrop, List.any_eq_true, List.mem_range, Nat.lt_succ_iff,
    decide_eq_true_eq]

theorem guarded_even (bad : Nat → Bool) (budget : Nat → Nat) (n : Nat)
    (even : n % 2 = 0) : guarded bad budget n = n/2 := by
  simp [guarded, step, even]

@[simp] theorem guarded_one (bad : Nat → Bool) (budget : Nat → Nat) :
    guarded bad budget 1 = 2 := rfl

theorem guarded_unit (bad : Nat → Bool) (budget : Nat → Nat) (n : Nat) :
    guarded bad budget n ≤ step n ∧ step n ≤ guarded bad budget n + 1 := by
  unfold guarded chooseParity
  repeat first | omega | split

theorem guarded_odd (bad : Nat → Bool) (budget : Nat → Nat) (n : Nat)
    (odd : n % 2 = 1) :
    guarded bad budget n = (3*n+1)/2 ∨ guarded bad budget n = (3*n-1)/2 := by
  have near := guarded_unit bad budget n
  rw [step, if_neg (by omega)] at near
  omega

theorem guarded_positive (bad : Nat → Bool) (budget : Nat → Nat) (n : Nat)
    (pos : 0 < n) : 0 < guarded bad budget n := by
  by_cases even : n % 2 = 0
  · rw [guarded_even bad budget n even]
    omega
  · have := guarded_odd bad budget n (by omega)
    omega

theorem run_positive (bad : Nat → Bool) (budget : Nat → Nat) (n t : Nat)
    (pos : 0 < n) : 0 < run bad budget n t := by
  induction t generalizing n with
  | zero => exact pos
  | succ t ih => exact ih _ (guarded_positive bad budget n pos)

theorem run_add (bad : Nat → Bool) (budget : Nat → Nat) (n a b : Nat) :
    run bad budget n (a+b) = run bad budget (run bad budget n a) b := by
  induction a generalizing n with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; exact ih _

theorem guarded_agrees_of_unflagged (bad : Nat → Bool) (budget : Nat → Nat) (n : Nat)
    (off : flagged bad n = false) (drop : ∃ j ≤ budget n, iterate n j < n) :
    guarded bad budget n = step n := by
  simp [guarded, off, (hasDrop_iff _ _).mpr drop]

theorem guarded_agrees (bad : Nat → Bool) (budget : Nat → Nat) (n : Nat)
    (clean : ∀ p, bad p = false) (drop : ∃ j ≤ budget n, iterate n j < n) :
    guarded bad budget n = step n := by
  exact guarded_agrees_of_unflagged bad budget n
    (by simp [Bool.eq_false_iff, flagged_iff, clean]) drop

private theorem step_width (n : Nat) (pos : 0 < n) :
    (step n).log2 ≤ n.log2 + 1 := by
  have h : 0 < step n ∧ step n ≤ 2*n := by unfold step; split <;> omega
  apply Nat.le_of_lt_succ
  apply (Nat.log2_lt (by omega : step n ≠ 0)).mpr
  rw [Nat.pow_succ]
  have : n < 2^(n.log2+1) := Nat.lt_log2_self
  omega

private theorem unflagged_of_clean (bad : Nat → Bool) (n : Nat)
    (clean : ∀ p ≤ n.log2+1, bad p = false) : flagged bad n = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨p, le, yes⟩ := (flagged_iff bad n).mp hit
  rw [clean p le] at yes
  contradiction

/-- A certified descent cannot be interrupted before it crosses the
initial threshold. At every state still at least that large, the remaining
suffix is itself a valid certificate within the local budget. -/
private theorem transfer_drop (bad : Nat → Bool) (budget : Nat → Nat)
    (mono : ∀ a b, a ≤ b → budget a ≤ budget b) (threshold n j : Nat)
    (within : j ≤ budget threshold) (drop : iterate n j < threshold)
    (clean : ∀ p ≤ n.log2+1+j, bad p = false) :
    ∃ t ≤ j, run bad budget n t < threshold := by
  induction j generalizing n with
  | zero => exact ⟨0, Nat.le_refl _, drop⟩
  | succ j ih =>
    by_cases low : n < threshold
    · exact ⟨0, Nat.zero_le _, low⟩
    have le : threshold ≤ n := by omega
    have off := unflagged_of_clean bad n (fun p hp => clean p (by omega))
    have same := guarded_agrees_of_unflagged bad budget n off
      ⟨j+1, Nat.le_trans within (mono _ _ le), Nat.lt_of_lt_of_le drop le⟩
    have width := step_width n (by omega)
    obtain ⟨t, ht, endpt⟩ := ih (step n) (by omega) drop
      (fun p hp => clean p (by omega))
    exact ⟨t+1, by omega, by rw [run, same]; exact endpt⟩

/-- A finite clean-checker prefix suffices to force a single descent. -/
theorem finite_descent (bad : Nat → Bool) (budget : Nat → Nat)
    (mono : ∀ a b, a ≤ b → budget a ≤ budget b) (n : Nat) (large : 1 < n)
    (clean : ∀ p ≤ n.log2+1+budget n, bad p = false) :
    ∃ t ≤ max 2 (budget n), run bad budget n t < n := by
  by_cases even : n % 2 = 0
  · exact ⟨1, by omega, by
      change guarded bad budget n < n
      rw [guarded_even bad budget n even]
      omega⟩
  by_cases hit : hasDrop n (budget n) = true
  · obtain ⟨j, hj, lower⟩ := (hasDrop_iff _ _).mp hit
    obtain ⟨t, bound, endpt⟩ := transfer_drop bad budget mono n n j hj lower
      (fun p hp => clean p (by omega))
    exact ⟨t, by omega, endpt⟩
  · have off := unflagged_of_clean bad n (fun p hp => clean p (by omega))
    have nextEven : guarded bad budget n % 2 = 0 := by
      rw [guarded, if_neg (by omega), if_neg (by simp [off]), if_neg hit]
      unfold chooseParity step
      rw [if_neg even]
      split <;> omega
    refine ⟨2, by omega, ?_⟩
    change guarded bad budget (guarded bad budget n) < n
    rw [guarded_even _ _ _ nextEven]
    have := guarded_odd bad budget n (by omega)
    omega

theorem clean_descent (bad : Nat → Bool) (budget : Nat → Nat)
    (mono : ∀ a b, a ≤ b → budget a ≤ budget b)
    (clean : ∀ p, bad p = false) (n : Nat) (large : 1 < n) :
    ∃ t ≤ max 2 (budget n), run bad budget n t < n :=
  finite_descent bad budget mono n large (fun p _ => clean p)

/-- Numeric code checks through the initial bit length plus the initial
budget suffice for the *entire* orbit to hit one by the displayed time. -/
theorem finite_time_bound (bad : Nat → Bool) (budget : Nat → Nat)
    (mono : ∀ a b, a ≤ b → budget a ≤ budget b) (n : Nat) (pos : 0 < n)
    (clean : ∀ p ≤ n.log2+1+budget n, bad p = false) :
    ∃ t ≤ n * max 2 (budget n), run bad budget n t = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases one : n = 1
    · exact ⟨0, Nat.zero_le _, one⟩
    obtain ⟨t, ht, smaller⟩ := finite_descent bad budget mono n (by omega) clean
    let m := run bad budget n t
    have mp : 0 < m := run_positive bad budget n t pos
    have lt : m < n := smaller
    have width : m.log2 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr
      (Nat.le_trans (Nat.log2_self_le (by omega)) (Nat.le_of_lt lt))
    have le := mono m n (Nat.le_of_lt lt)
    obtain ⟨u, hu, done⟩ := ih m lt mp (fun p hp => clean p (by omega))
    refine ⟨t+u, ?_, (run_add bad budget n t u).trans done⟩
    calc
      _ ≤ max 2 (budget n) + m * max 2 (budget n) :=
        Nat.add_le_add ht (Nat.le_trans hu (Nat.mul_le_mul_left _ (by omega)))
      _ = (m+1) * max 2 (budget n) := by rw [Nat.succ_mul, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ lt

theorem clean_time_bound (bad : Nat → Bool) (budget : Nat → Nat)
    (mono : ∀ a b, a ≤ b → budget a ≤ budget b)
    (clean : ∀ p, bad p = false) (n : Nat) (pos : 0 < n) :
    ∃ t ≤ n * max 2 (budget n), run bad budget n t = 1 :=
  finite_time_bound bad budget mono n pos (fun p _ => clean p)

private theorem forced_growth (bad : Nat → Bool) (budget : Nat → Nat)
    (p n : Nat) (hit : bad p = true) (threshold : p ≤ n.log2+1)
    (odd : n % 2 = 1) (large : 1 < n) :
    n < guarded bad budget n ∧ guarded bad budget n % 2 = 1 := by
  have on : flagged bad n = true := (flagged_iff _ _).mpr ⟨p, threshold, hit⟩
  rw [guarded, if_neg (by omega), if_pos on]
  unfold chooseParity step
  rw [if_neg (by omega : ¬n % 2 = 0)]
  split <;> omega

/-- Every sufficiently large odd start grows forever once a bad code exists. -/
theorem bad_orbit_of_width (bad : Nat → Bool) (budget : Nat → Nat)
    (p n : Nat) (hit : bad p = true) (threshold : p ≤ n.log2+1)
    (odd : n % 2 = 1) (large : 1 < n) (t : Nat) :
    n+t ≤ run bad budget n t ∧ run bad budget n t % 2 = 1 := by
  induction t generalizing n with
  | zero => exact ⟨Nat.le_refl _, odd⟩
  | succ t ih =>
    obtain ⟨grows, next⟩ := forced_growth bad budget p n hit threshold odd large
    have width : n.log2 ≤ (guarded bad budget n).log2 := (Nat.le_log2 (by omega)).mpr
      (Nat.le_trans (Nat.log2_self_le (by omega)) (Nat.le_of_lt grows))
    obtain ⟨bound, parity⟩ := ih (guarded bad budget n) (by omega) next (by omega)
    rw [run]
    exact ⟨by omega, parity⟩

theorem bad_orbit (bad : Nat → Bool) (budget : Nat → Nat)
    (p n : Nat) (hit : bad p = true) (threshold : 2^p ≤ n)
    (odd : n % 2 = 1) (large : 1 < n) (t : Nat) :
    n+t ≤ run bad budget n t ∧ run bad budget n t % 2 = 1 :=
  bad_orbit_of_width bad budget p n hit
    (Nat.le_succ_of_le ((Nat.le_log2 (by omega)).mpr threshold)) odd large t

/-- Successful termination of a single Mersenne input of width w rules
out every bad code through w, regardless of the budget. -/
theorem width_necessary (bad : Nat → Bool) (budget : Nat → Nat)
    (w : Nat) (large : 2 ≤ w) (halts : ∃ t, run bad budget (2^w-1) t = 1) :
    ∀ p ≤ w, bad p = false := by
  intro p hp
  apply Bool.eq_false_iff.mpr
  intro hit
  have pow : 2^2 ≤ (2 : Nat)^w := Nat.pow_le_pow_right (by decide) large
  have even : (2 : Nat)^w % 2 = 0 := Nat.two_pow_mod_two_eq_zero.mpr (by omega)
  have width : w ≤ (2^w-1 : Nat).log2+1 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    have lt : 2^w-1 < 2^((2^w-1 : Nat).log2+1) := Nat.lt_log2_self
    omega
  obtain ⟨t, done⟩ := halts
  have grows := (bad_orbit_of_width bad budget p (2^w-1) hit
    (by omega) (by omega) (by omega) t).1
  omega

/-- The initial width and its largest budget bound the code numbers
needed for a simultaneous guarantee for all positive inputs below 2^w. -/
theorem width_sufficient (bad : Nat → Bool) (budget : Nat → Nat)
    (mono : ∀ a b, a ≤ b → budget a ≤ budget b) (w : Nat)
    (clean : ∀ p ≤ w + budget (2^w-1), bad p = false)
    (n : Nat) (pos : 0 < n) (small : n < 2^w) :
    ∃ t ≤ (2^w-1) * max 2 (budget (2^w-1)), run bad budget n t = 1 := by
  have width := (Nat.log2_lt (by omega : n ≠ 0)).mpr small
  have cost := mono n (2^w-1) (by omega)
  obtain ⟨t, bound, done⟩ := finite_time_bound bad budget mono n pos
    (fun p hp => clean p (by omega))
  exact ⟨t, Nat.le_trans bound (Nat.mul_le_mul (by omega) (by omega)), done⟩

/-- Universal termination is equivalent to the absence of bad codes.
A primitive recursive proof checker and budget give an arithmetic
instance. The metamathematical argument is separate from this theorem. -/
theorem termination_iff (bad : Nat → Bool) (budget : Nat → Nat)
    (mono : ∀ a b, a ≤ b → budget a ≤ budget b) :
    (∀ n : Nat, 0 < n → ∃ t, run bad budget n t = 1) ↔ (∀ p, bad p = false) := by
  constructor
  · intro all p
    apply Bool.eq_false_iff.mpr
    intro hit
    have pos := Nat.two_pow_pos p
    obtain ⟨t, done⟩ := all (2 * 2^p + 1) (by omega)
    have grows := (bad_orbit bad budget p (2 * 2^p + 1) hit
      (by omega) (by omega) (by omega) t).1
    omega
  · intro clean n pos
    obtain ⟨t, _, done⟩ := clean_time_bound bad budget mono clean n pos
    exact ⟨t, done⟩

/-- Even the first parity split is rigid at unit distance. If the output
parities at zero and one agree with Collatz and adding two always flips
the next parity, there is no freedom to make any unit-sized edit. -/
theorem unit_flip_rigidity (f : Nat → Nat)
    (zero : f 0 % 2 = 0) (one : f 1 % 2 = 0)
    (unit : ∀ n, f n ≤ step n + 1 ∧ step n ≤ f n + 1)
    (flip : ∀ n, f (n+2) % 2 ≠ f n % 2) :
    ∀ n, f n = step n := by
  intro n
  have parity : f n % 2 = step n % 2 := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 => exact zero
      | 1 => exact one
      | k+2 =>
        have prev := ih k (by omega)
        have next := flip k
        have lift : step (k+2) = step k + stepScale k := by
          simpa using step_add_two_mul k 1
        unfold stepScale at lift
        split at lift <;> omega
  have := unit n
  omega

/-- The bit-length budget already loses this split between 1 and 3:
the ordinary orbit from 3 is 3,5,8, so the guard makes its first output 4. -/
theorem width_flip_failure (bad : Nat → Bool) (clean : ∀ p, bad p = false) :
    guarded bad (fun n => n.log2 + 1) 1 % 2 =
      guarded bad (fun n => n.log2 + 1) 3 % 2 := by
  have off := unflagged_of_clean bad 3 (fun p _ => clean p)
  rw [guarded_one, guarded, if_neg (by decide), if_neg (by simp [off])]
  decide

/-- With twice the bit length, 5 descends within budget while 7 first
descends on the seventh clock. Their guarded outputs are 8 and 10. -/
theorem double_width_flip_failure (bad : Nat → Bool) (clean : ∀ p, bad p = false) :
    guarded bad (fun n => 2*(n.log2 + 1)) 5 = 8 ∧
    guarded bad (fun n => 2*(n.log2 + 1)) 7 = 10 := by
  have off₅ := unflagged_of_clean bad 5 (fun p _ => clean p)
  have off₇ := unflagged_of_clean bad 7 (fun p _ => clean p)
  unfold guarded
  rw [off₅, off₇]
  decide

end CollatzUnitGuard
