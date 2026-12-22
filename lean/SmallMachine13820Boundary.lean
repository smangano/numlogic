import SmallMachine13820Runs
import SmallMachine13820Sparse

/-!
# Reaching the first zero on table 13820

The first zero moves down one position per tick, even when the other
zero disappears or is replaced by a new one higher up. The tick deleting
that first zero brings the orbit to a word of ones or to a single zero
between an odd number of low ones and a single high one.
-/

namespace SmallMachine13820
open SmallMachineSlow
open SmallMachineRegular (width)
open SmallMachinePump (run_add)

def Boundary (x : Nat) : Prop :=
  (∃ n, x = M n) ∨ (∃ a, a%2 = 1 ∧ x = W a 1)

private theorem first_tick (x k : Nat) :
    run 13820 x (k+1) = run 13820 (tick 13820 x) k := by
  rw [Nat.add_comm, run_add]; rfl

/-- After a+1 steps the original zero at position a has been dropped.
The second and third run lengths can change without affecting this clock. -/
theorem boundary_hit (a : Nat) :
    (∀ c, Boundary (run 13820 (W a c) (a+1))) ∧
    (∀ b c, b%2 = 1 → Boundary (run 13820 (D a b c) (a+1))) := by
  induction a with
  | zero =>
    constructor
    · intro c
      exact .inl ⟨_, W_end c⟩
    · intro b c hb
      by_cases hc : c%2 = 0
      · exact .inl ⟨_, D_end_even b hc⟩
      · exact .inr ⟨b+1+c, by omega, D_end_odd b (by omega)⟩
  | succ a ih =>
    constructor
    · intro c
      rw [first_tick]
      by_cases ha : (a+1)%2 = 0
      · rw [W_even ha]
        exact ih.1 _
      by_cases hc : c%2 = 0
      · rw [W_odd_even (by omega) hc]
        exact ih.1 _
      rw [W_odd_odd (by omega) (by omega)]
      exact ih.2 _ _ (by omega)
    · intro b c hb
      rw [first_tick]
      by_cases ha : (a+1)%2 = 1
      · rw [D_odd ha hb]
        exact ih.2 _ _ hb
      by_cases hc : c%2 = 0
      · rw [D_even_even (by omega) b hc]
        exact ih.1 _
      rw [D_even_odd (by omega) b (by omega)]
      exact ih.2 _ _ (by omega)

theorem boundary (x : Nat) : ∃ t, (∃ n, run 13820 x t = M n) ∨
    (∃ a, a%2 = 1 ∧ run 13820 x t = W a 1) := by
  have reach {y : Nat} (h : Sparse y) : ∃ k, Boundary (run 13820 y k) := by
    cases h with
    | bare n => exact ⟨0, .inl ⟨n,rfl⟩⟩
    | single a c => exact ⟨a+1, (boundary_hit a).1 c⟩
    | double a b c hb => exact ⟨a+1, (boundary_hit a).2 b c hb⟩
  obtain ⟨k,hk⟩ := reach (enter x)
  refine ⟨width x + k, ?_⟩
  rw [run_add]
  exact hk

/-- Above the original top bit at most the two flush bits remain. -/
theorem scan_width (q : State) (x : Nat) :
    width (scan 13820 q x) ≤ width x + 2 := by
  induction x using Nat.strongRecOn generalizing q with
  | ind x ih =>
    by_cases hx : x = 0
    · subst x; revert q; decide +kernel
    have h := ih (x/2) (by omega) (next 13820 q (low x))
    have step := scan_step flushes q x
    have bit : out 13820 q (low x) < 2 := Nat.mod_lt _ (by decide)
    rw [width.eq_1 (scan 13820 q x), width.eq_1 x, if_neg hx]
    split
    · exact Nat.zero_le _
    rw [show scan 13820 q x / 2 = scan 13820 (next 13820 q (low x)) (x/2) by omega]
    omega

theorem tick_width (x : Nat) : width (tick 13820 x) ≤ width x + 1 := by
  by_cases hx : x = 0
  · subst x; decide +kernel
  rw [tick_step flushes, width.eq_1 x, if_neg hx]
  exact scan_width _ _

theorem run_width (x t : Nat) : width (run 13820 x t) ≤ width x + t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => exact Nat.le_trans (tick_width _) (Nat.succ_le_succ ih)

end SmallMachine13820
