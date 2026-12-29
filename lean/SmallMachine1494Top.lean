import SmallMachineGrowth

/-!
# The two possible width changes on 1494

A raw scan of a nonzero row either adds two bits at the top or
removes the top bit. In the latter case the preceding output bit
must be one, since an output of zero always resets the state to A.
At the bottom the tick discards one further bit.
-/

namespace SmallMachine1494Top
open SmallMachineSlow

/-- Number of binary digits, with zero represented by the empty row. -/
def width (x : Nat) : Nat := if x = 0 then 0 else x.log2 + 1

@[simp] theorem width_zero : width 0 = 0 := rfl

theorem width_le_iff {x k : Nat} : width x ≤ k ↔ x < 2^k := by
  by_cases h : x = 0
  · subst x
    exact iff_of_true (Nat.zero_le _) (Nat.two_pow_pos _)
  rw [width, if_neg h]
  exact Nat.log2_lt h

theorem width_step {x : Nat} (h : x ≠ 0) : width x = width (x/2) + 1 := by
  by_cases big : 2 ≤ x
  · rw [width, if_neg h, Nat.log2_def x, if_pos big, width, if_neg (by omega)]
  · rw [show x = 1 by omega]
    decide

theorem zero : tick 1494 0 = 0 := by decide +kernel

/-- The raw width alternatives hold for every starting state, before
discarding the low output bit. Only a non-A start can erase the row. -/
theorem scan_move {x : Nat} (h : x ≠ 0) (q : State) :
    (width (scan 1494 q x) = width x + 2 ∨ width (scan 1494 q x) + 1 = width x) ∧
    (scan 1494 q x = 0 → q ≠ 0) := by
  induction x using Nat.strongRecOn generalizing q with
  | ind x ih =>
    by_cases one : x = 1
    · subst x
      revert q
      decide +kernel
    let r := next 1494 q (low x)
    let b := out 1494 q (low x)
    obtain ⟨move, nz⟩ := ih (x/2) (by omega) (by omega) r
    have bit : b < 2 := Nat.mod_lt _ (by decide)
    have reset : b = 0 → r = 0 :=
      (by decide +kernel : ∀ (a : State) (d : Bit),
        out 1494 a d = 0 → next 1494 a d = 0) q (low x)
    have e : scan 1494 q x = b + 2 * scan 1494 r (x/2) :=
      scan_step (by decide +kernel) q x
    have pos : scan 1494 q x ≠ 0 := by
      intro z
      exact nz (by omega) (reset (by omega))
    -- Keep irrelevant implications out of omega to avoid classical decidability.
    clear reset nz
    have step := width_step pos
    rw [show scan 1494 q x / 2 = scan 1494 r (x/2) by omega] at step
    have := width_step h
    exact ⟨by omega, fun z => (pos z).elim⟩

/-- G grows by one, S loses two. A nonzero row has no other move. -/
theorem dichotomy {x : Nat} (h : x ≠ 0) :
    width (tick 1494 x) = width x + 1 ∨ width (tick 1494 x) + 2 = width x := by
  obtain ⟨move,nz⟩ := scan_move h 0
  rw [width_step (fun z => nz z rfl)] at move
  clear nz
  unfold tick
  omega

end SmallMachine1494Top
