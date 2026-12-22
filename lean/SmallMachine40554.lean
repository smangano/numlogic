import SmallMachine13820Sparse
import SmallMachine13820Runs
import SmallMachineFamilies

/-!
# Starting the 13820 scanner in state C

The rows of 40554 match 13820 after a rotation. A low one fed to A
selects C and the output of that one is deleted by the tick. This gives
one-step formulas for 40554 even when the first run is empty.
-/

namespace SmallMachine40554
open SmallMachineSlow SmallMachine13820
open SmallMachineFamilies (relabel)
open SmallMachineRemainder (SameRows)
open SmallMachinePump (run_add)
open SmallMachineRegular (width)

theorem rows : SameRows 40554 13820 (relabel 2 false) := by decide +kernel

theorem tick_zero : tick 40554 0 = 0 := by decide +kernel

theorem start_C (x : Nat) : tick 40554 x = scan 13820 2 x / 2 := by
  unfold tick
  rw [rows.scan_eq]
  rfl

/-- The extra low bit survives as a marker only when x itself is odd. -/
theorem marker (x : Nat) : tick 13820 (2*x+1) = 2*tick 40554 x + x%2 := by
  rw [tick_step SmallMachine13820.flushes,
    show low (2*x+1) = 1 from Fin.ext (by change (2*x+1)%2 = 1; omega),
    show (2*x+1)/2 = x by omega, show next 13820 0 1 = 2 by decide, start_C]
  have copy : ∀ b : Bit, out 13820 2 b = b.val := by decide +kernel
  rw [scan_step SmallMachine13820.flushes, copy]
  change x%2 + _ = 2*((x%2 + _)/2) + x%2
  omega

theorem transfer (x : Nat) : tick 40554 x = tick 13820 (2*x+1) / 2 := by
  rw [marker]; omega

/-- Above the moving cut every incoming state preserves the two-zero family.
The fixed initial state for a whole tick here is C. -/
theorem enter (x : Nat) : Sparse (run 40554 x (width x)) := by
  suffices ∀ m y, Tail m y → Sparse (run 40554 y m) from this _ _ (initial x)
  intro m
  induction m with
  | zero => exact fun _ h => h
  | succ m ih =>
    intro y hy
    rw [Nat.add_comm, run_add]
    change Sparse (run 40554 (tick 40554 y) m)
    rw [start_C]
    exact ih _ (scan_tail hy 2)

private theorem lift_m (n : Nat) :
    tick 40554 (M n) = tick 13820 (M (n+1)) / 2 := by
  rw [transfer, Nat.add_comm (2 * M n)]; rfl

private theorem lift_w (a c : Nat) :
    tick 40554 (W a c) = tick 13820 (W (a+1) c) / 2 := by
  rw [transfer, Nat.add_comm (2 * W a c)]; rfl

private theorem lift_d (a b c : Nat) :
    tick 40554 (D a b c) = tick 13820 (D (a+1) b c) / 2 := by
  rw [transfer, Nat.add_comm (2 * D a b c)]; rfl

private theorem drop_one (a x : Nat) : ones (a+1) x / 2 = ones a x := by
  rw [ones]; omega

theorem m_even {a : Nat} (ha : (a+1)%2 = 0) :
    tick 40554 (M (a+1)) = M a := by
  rw [lift_m, M_odd (by omega)]
  exact drop_one _ _

theorem m_odd {a : Nat} (ha : (a+1)%2 = 1) :
    tick 40554 (M (a+1)) = W a 1 := by
  rw [lift_m, M_even (by omega)]
  exact drop_one _ _

theorem w_odd {a : Nat} (ha : (a+1)%2 = 1) (c : Nat) :
    tick 40554 (W (a+1) c) = W a (c+1) := by
  rw [lift_w, W_even (by omega)]
  exact drop_one _ _

theorem w_even_even {a c : Nat} (ha : (a+1)%2 = 0) (hc : c%2 = 0) :
    tick 40554 (W (a+1) c) = W a c := by
  rw [lift_w, W_odd_even (by omega) hc]
  exact drop_one _ _

theorem w_even_odd {a c : Nat} (ha : (a+1)%2 = 0) (hc : c%2 = 1) :
    tick 40554 (W (a+1) c) = D a c 1 := by
  rw [lift_w, W_odd_odd (by omega) hc]
  exact drop_one _ _

theorem w_end_even {c : Nat} (hc : c%2 = 0) :
    tick 40554 (W 0 c) = M c := by
  rw [lift_w, W_odd_even (by decide) hc]
  change 2 * M c / 2 = M c
  omega

theorem w_end_odd {c : Nat} (hc : c%2 = 1) :
    tick 40554 (W 0 c) = W c 1 := by
  rw [lift_w, W_odd_odd (by decide) hc]
  change 2 * W c 1 / 2 = W c 1
  omega

theorem d_even {a b : Nat} (ha : (a+1)%2 = 0) (hb : b%2 = 1) (c : Nat) :
    tick 40554 (D (a+1) b c) = D a b (c+1) := by
  rw [lift_d, D_odd (by omega) hb]
  exact drop_one _ _

theorem d_odd_even {a c : Nat} (ha : (a+1)%2 = 1) (b : Nat) (hc : c%2 = 0) :
    tick 40554 (D (a+1) b c) = W a (b+1+c) := by
  rw [lift_d, D_even_even (by omega) b hc]
  exact drop_one _ _

theorem d_odd_odd {a c : Nat} (ha : (a+1)%2 = 1) (b : Nat) (hc : c%2 = 1) :
    tick 40554 (D (a+1) b c) = D a (b+1+c) 1 := by
  rw [lift_d, D_even_odd (by omega) b hc]
  exact drop_one _ _

theorem d_end {b : Nat} (hb : b%2 = 1) (c : Nat) :
    tick 40554 (D 0 b c) = W b (c+1) := by
  rw [lift_d, D_odd (by decide) hb]
  change 2 * W b (c+1) / 2 = W b (c+1)
  omega

end SmallMachine40554
