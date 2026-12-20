import SmallMachine17169

/-! Bound the score at tick two in terms of the input bit length. -/

namespace SmallMachine17169
open SmallMachineSlow SmallMachineCost

private theorem tick_width {x n : Nat} (hx : x < 2^n) : tick 17169 x < 2^(n+1) := by
  have bound (q : State) : scan 17169 q x < 2^n * 4 := by
    induction n generalizing x q with
    | zero =>
      rw [show x = 0 by simp at hx; omega, scan_zero]
      exact (by decide +kernel : ∀ s : State, flush 17169 s < 4) q
    | succ n ih =>
      rw [Nat.pow_succ] at hx
      have := ih (x := x/2) (by omega) (next 17169 q (low x))
      rw [scan_step (c := 17169) checked.1, Nat.pow_succ]
      unfold out
      omega
  rw [tick, Nat.pow_succ]
  have := bound 0
  omega

-- Three units cover the final charge after the first full window.
-- Earlier registers also account for the first-window surcharge.
private def allowance (s : Nat) : Nat :=
  [3,0,3,1,3,0,3,5,3,1,3,3,5,0,6,5][s]?.getD 3

private theorem cost_width (x n s : Nat) (hx : x < 2^n) (hs : s < 32) :
    cost rule s x ≤ 6*n + allowance s := by
  have check : ∀ i ∈ List.range 32, finish rule i ≤ allowance i ∧
      ∀ b ∈ List.range 2, advance rule i b < 32 ∧
        pay rule i b + allowance (advance rule i b) ≤ 6 + allowance i := by decide +kernel
  induction n generalizing x s with
  | zero =>
    rw [show x = 0 by simp at hx; omega, cost, if_pos rfl]
    simpa using (check s (List.mem_range.mpr hs)).1
  | succ n ih =>
    obtain ⟨last,step⟩ := check s (List.mem_range.mpr hs)
    by_cases hz : x = 0
    · rw [cost, if_pos hz]
      omega
    obtain ⟨next,price⟩ := step (x%2) (List.mem_range.mpr (by omega))
    rw [Nat.pow_succ] at hx
    have := ih (x/2) _ (by omega) next
    rw [cost_step _ _ _ (by omega)]
    omega

/-- Each tick adds at most one bit. At the root six units per bit suffice. -/
theorem time_score (x n : Nat) (hx : x < 2^n) :
    score (run 17169 x 2) ≤ 6*(n+2) :=
  cost_width _ _ rule.root (tick_width (tick_width hx)) (by decide)

end SmallMachine17169
