import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

/-!
# Finding an interval free of exceptional indices

Among |E|+1 disjoint candidate intervals, at least one avoids E.
The hypotheses leave room for all of them in [Q,Q+Q/8).
-/

namespace SmallMachineRank.Low

theorem stretch {Q r : ℕ} (hr : 0 < r) (_hQ : 0 < Q) (E : Finset ℕ)
    (small : 32 * r * E.card ≤ Q) (room : 32 * r ≤ Q) :
    ∃ a : ℕ, Q ≤ a ∧ a+r ≤ Q+Q/8 ∧ ∀ s : ℕ, a ≤ s → s < a+r → s ∉ E := by
  let start (i : ℕ) := Q + r*i
  have space (i : ℕ) (hi : i ≤ E.card) : start i + r ≤ Q+Q/8 := by
    have ri := Nat.mul_le_mul_left r hi
    rw [Nat.mul_assoc] at small
    unfold start
    omega
  by_contra bad
  have hit (i : ℕ) : ∃ s : ℕ, i ≤ E.card → start i ≤ s ∧ s < start i+r ∧ s ∈ E := by
    by_cases hi : i ≤ E.card
    · by_contra none
      apply bad
      refine ⟨start i,Nat.le_add_right _ _,space i hi,?_⟩
      intro s hs lt mem
      exact none ⟨s,fun _ => ⟨hs,lt,mem⟩⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  let f (i : ℕ) := Classical.choose (hit i)
  have on (i : ℕ) (hi : i ∈ Finset.range (E.card+1)) :
      start i ≤ f i ∧ f i < start i+r ∧ f i ∈ E :=
    Classical.choose_spec (hit i) (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have inj : Set.InjOn f ↑(Finset.range (E.card+1)) := by
    intro i hi j hj eq
    have fi := on i hi
    have fj := on j hj
    have sep (a b : ℕ) (ab : a < b) : start a + r ≤ start b := by
      have := Nat.mul_le_mul_left r ab
      rw [Nat.mul_succ] at this
      unfold start
      omega
    rcases Nat.lt_trichotomy i j with lt|e|gt
    · have := sep i j lt; omega
    · exact e
    · have := sep j i gt; omega
  have many := Finset.card_le_card_of_injOn f
    (show Set.MapsTo f ↑(Finset.range (E.card+1)) ↑E from fun i hi => (on i hi).2.2) inj
  rw [Finset.card_range] at many
  omega

end SmallMachineRank.Low
