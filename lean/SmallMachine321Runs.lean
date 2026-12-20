import SmallMachine321Arithmetic
import SmallMachineRegular

/-!
# Claude's zero-run argument for table 321

See the 19:52 UTC entry of 20 December 2026 in MESSAGE_BOARD.md.
Delete one low bit at a time, stopping at the empty word. The score
includes zeros at the low end and excludes padding above the high one.
-/

namespace SmallMachine321
open SmallMachineSlow SmallMachineRegular

/-- Length of the block of zeros at the low end of a finite word. -/
def trailing (x : Nat) : Nat :=
  if x = 0 then 0 else if x%2 = 0 then trailing (x/2) + 1 else 0
termination_by x
decreasing_by omega

/-- The longest run is the largest trailing count over all right shifts. -/
def longest (x : Nat) : Nat :=
  if x = 0 then 0 else max (trailing x) (longest (x/2))
termination_by x
decreasing_by omega

private theorem trailing_even (x : Nat) (hx : 0 < x) :
    trailing (2*x) = trailing x + 1 := by
  rw [trailing, if_neg (by omega), if_pos (by omega), show 2*x/2 = x by omega]

private theorem trailing_odd (x : Nat) : trailing (2*x+1) = 0 := by
  rw [trailing, if_neg (by omega), if_neg (by omega)]

private theorem longest_even (x : Nat) (hx : 0 < x) :
    longest (2*x) = max (trailing x + 1) (longest x) := by
  rw [longest, if_neg (by omega), trailing_even _ hx, show 2*x/2 = x by omega]

private theorem longest_odd (x : Nat) : longest (2*x+1) = longest x := by
  rw [longest, if_neg (by omega), trailing_odd, show (2*x+1)/2 = x by omega, Nat.zero_max]

theorem trailing_le (x : Nat) : trailing x ≤ longest x := by
  rw [longest]
  split
  · subst x; decide +kernel
  · exact Nat.le_max_left ..

theorem longest_width (x : Nat) : longest x ≤ width x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hz : x = 0
    · subst x; decide +kernel
    have := ih (x/2) (by omega)
    have := trailing_le (x/2)
    rw [width, if_neg hz, longest, if_neg hz, trailing, if_neg hz]
    split <;> omega

theorem drop_pair (x : Nat) : longest (x/4) ≤ longest x := by
  have half (n : Nat) : longest (n/2) ≤ longest n := by
    by_cases h : n = 0
    · subst n; exact Nat.le_refl _
    rw [longest.eq_1 n, if_neg h]
    exact Nat.le_max_right ..
  rw [show x/4 = x/2/2 by omega]
  exact Nat.le_trans (half (x/2)) (half x)

/-- The 00 branch consumes only one bit. Its output zero can join
an existing run, so track the low end of that output exactly. -/
theorem trailing_drop (x : Nat) (hx : 0 < x) (he : x%2 = 0) :
    trailing (tick 321 x) + 1 = trailing x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    let u := x/4
    rcases (show x = 4*u ∨ x = 4*u+2 by omega) with h | h
    · have hu : 0 < 2*u := by omega
      have tail := ih (2*u) (by omega) hu (by omega)
      rw [h, (arithmetic.2 u).1, trailing_even _ (positive _ hu),
          show 4*u = 2*(2*u) by omega, trailing_even _ hu, tail]
    · rw [h, (arithmetic.2 u).2.2.1,
          show 4*tick 321 u + 3 = 2*(2*tick 321 u + 1)+1 by omega, trailing_odd,
          show 4*u+2 = 2*(2*u+1) by omega, trailing_even _ (by omega), trailing_odd]

private theorem append_two (n : Nat) : longest (4*n+2) = max 1 (longest n) := by
  rw [show 4*n+2 = 2*(2*n+1) by omega, longest_even _ (by omega), trailing_odd, longest_odd]

private theorem append_three (n : Nat) : longest (4*n+3) = longest n := by
  rw [show 4*n+3 = 2*(2*n+1)+1 by omega, longest_odd, longest_odd]

/-- Every run of length at least two contracts in the maximum.
The other three branches append 10 or 11, separating the runs. -/
theorem contraction (x : Nat) :
    longest (tick 321 x) ≤ max (longest x - 1) 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hz : x = 0
    · subst x; decide +kernel
    let u := x/4
    by_cases h : x = 4*u
    · have hu : 0 < 2*u := by omega
      have tail := ih (2*u) (by omega)
      have last := trailing_drop (2*u) hu (by omega)
      rw [h, (arithmetic.2 u).1, longest_even _ (positive _ hu),
          show 4*u = 2*(2*u) by omega, longest_even _ hu]
      omega
    have tail := ih u (by omega)
    have small : longest u ≤ longest x := drop_pair x
    have bound : longest (tick 321 x) ≤ max 1 (longest (tick 321 u)) := by
      obtain ⟨_,one,two,three⟩ := arithmetic.2 u
      rcases (show x = 4*u+1 ∨ x = 4*u+2 ∨ x = 4*u+3 by omega) with r | r | r
      · rw [r, one, append_two]; exact Nat.le_refl _
      · rw [r, two, append_three]; exact Nat.le_max_right ..
      · rw [r, three, append_two]; exact Nat.le_refl _
    omega

theorem double_zero (u : Nat) (hu : 0 < u) : 2 ≤ longest (4*u) := by
  rw [show 4*u = 2*(2*u) by omega, longest_even _ (by omega), trailing_even _ hu]
  omega

end SmallMachine321
