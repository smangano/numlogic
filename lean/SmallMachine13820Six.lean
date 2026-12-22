import SmallMachine13820Runs

/-!
# Moving a zero across six ones on 13820

In W(a,c), a and c are odd. The second zero is created and erased
during each six-step passage. The exits at a = 1, 3 and 5 differ.
-/

namespace SmallMachine13820
open SmallMachineSlow
open SmallMachinePump (run_add)

theorem six {a c : Nat} (ha : a%2 = 1) (hc : c%2 = 1) :
    run 13820 (W (a+6) c) 6 = W a (c+6) := by
  change tick 13820 (tick 13820 (tick 13820 (tick 13820 (tick 13820
    (tick 13820 (W (a+6) c)))))) = _
  rw [W_odd_odd (by omega) hc, D_even_odd (by omega) _ (by decide),
      D_odd (by omega) (by omega), D_even_even (by omega) _ (by decide),
      W_odd_even (by omega) (by omega), W_even (by omega)]

theorem exit_one {c : Nat} (hc : c%2 = 1) :
    run 13820 (W 1 c) 2 = W (c+2) 1 := by
  change tick 13820 (tick 13820 (W 1 c)) = _
  rw [W_odd_odd (by decide) hc, D_end_odd _ (by decide)]

theorem exit_three {c : Nat} (hc : c%2 = 1) :
    run 13820 (W 3 c) 4 = M (c+5) := by
  change tick 13820 (tick 13820 (tick 13820 (tick 13820 (W 3 c)))) = _
  rw [W_odd_odd (by decide) hc, D_even_odd (by decide) _ (by decide),
    D_odd (by decide) (by omega), D_end_even _ (by decide)]

theorem exit_five {c : Nat} (hc : c%2 = 1) :
    run 13820 (W 5 c) 6 = M (c+6) := by
  change tick 13820 (tick 13820 (tick 13820 (tick 13820 (tick 13820
    (tick 13820 (W 5 c)))))) = _
  rw [W_odd_odd (by decide) hc, D_even_odd (by decide) _ (by decide),
    D_odd (by decide) (by omega), D_even_even (by decide) _ (by decide),
    W_odd_even (by decide) (by omega), W_end]

theorem slide (k : Nat) {a c : Nat} (ha : a%2 = 1) (hc : c%2 = 1) :
    run 13820 (W (a+6*k) c) (6*k) = W a (c+6*k) := by
  induction k generalizing c with
  | zero => simp [run]
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm (6*k) 6, run_add,
      six (by omega) hc, ih (by omega)]
    rw [show c+6+6*k = c+(6+6*k) by omega]

theorem from_one (k : Nat) :
    run 13820 (W (1+6*k) 1) (6*k+2) = W (3+6*k) 1 := by
  rw [run_add, slide k (by decide) (by decide), exit_one (by omega),
    show 1+6*k+2 = 3+6*k by omega]

theorem from_three (k : Nat) :
    run 13820 (W (3+6*k) 1) (6*k+4) = M (6*(k+1)) := by
  rw [run_add, slide k (by decide) (by decide), exit_three (by omega),
    show 1+6*k+5 = 6*(k+1) by omega]

theorem from_five (k : Nat) :
    run 13820 (W (5+6*k) 1) (6*k+6) = M (6*(k+1)+1) := by
  rw [run_add, slide k (by decide) (by decide), exit_five (by omega),
    show 1+6*k+6 = 6*(k+1)+1 by omega]

theorem returns (k : Nat) :
    run 13820 (M (6*k)) (6*k+2) = M (6*k) := by
  cases k with
  | zero => decide +kernel
  | succ k =>
    have h : run 13820 (M (6*(k+1))) 1 = W (5+6*k) 1 := by
      rw [show 6*(k+1) = 5+6*k+1 by omega]
      exact M_even (by omega)
    rw [show 6*(k+1)+2 = 1+(6*k+6)+1 by omega, run_add, run_add _ _ 1, h, from_five]
    exact M_odd (by omega)

end SmallMachine13820
