import Assembly

/-!
# The independent-head obstruction for shortcut Collatz

The hypotheses on the relation are exactly rationality (a one-way
two-tape reader), well-foundedness on positive integers and transitivity.
The reader and the waiting horizon are fixed as the cutoff X increases.
-/

namespace SmallMachineRank.Heads
open Collatz.Arctic.Heads SmallMachineFiveArithmetic Cone

/-- Discharges the explicit analytic premise of the Lean 4.29 reduction. -/
theorem rate_estimate (r B : ℕ) : RateEstimate r B := by
  intro R p ne profile
  exact batch_test (batches R p ne profile r B 24 le_rfl)

/-- No fixed waiting time suffices above any fixed cutoff. -/
theorem independent_head_barrier {R : Rel} (rat : Rational R)
    (wf : WellFounded (Edge R)) (tr : Trans R) (r B : ℕ) :
    ¬DelayedAbove (rule false) R r B :=
  barrier_of_estimate (rate_estimate r B) rat wf tr

/-- For all sufficiently large integer cutoffs X, count distinct positive
seeds at most X, above B through tick r, with no strict comparison below
the seed on ticks 1 through r. -/
theorem independent_head_misses {R : Rel} (rat : Rational R)
    (wf : WellFounded (Edge R)) (tr : Trans R) (r B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, (X : ℝ)^(1-η) ≤ misses R r B X := by
  obtain ⟨p,ne,profile,_⟩ := reduction rat wf
  exact batch_asymptotic tr (fun n hn => batches R p ne profile r B n hn) η hη

open Classical Collatz.Arctic

/-- The quantitative conclusion with the map, interval and failed comparisons
visible. T halves even numbers and maps odd x to (3*x+1)/2. R x y means y
ranks strictly below x. No auxiliary score or analytic premise occurs here. -/
theorem shortcut_misses {R : ℕ → ℕ → Prop} (rat : Rational R)
    (wf : WellFounded (Edge R)) (tr : Trans R) (r B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, (X : ℝ)^(1-η) ≤
      (((Finset.Icc 1 X).filter (fun x =>
        (∀ i ≤ r, B < T^[i] x) ∧ (∀ i, 0 < i → i ≤ r → ¬R x (T^[i] x)))).card : ℝ) := by
  obtain ⟨X₀,large⟩ := independent_head_misses rat wf tr r B η hη
  refine ⟨X₀,?_⟩
  intro X hX
  apply (large X hX).trans
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  obtain ⟨mem,miss⟩ := Finset.mem_filter.mp hx
  have pos : B < x := miss.1 0 (Nat.zero_le _)
  have le := Finset.mem_range.mp mem
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  simpa only [HeadCount.Miss,atTime_shortcut] using miss

end SmallMachineRank.Heads
