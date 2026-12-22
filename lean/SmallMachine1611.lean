import SmallMachine1611Table
import SmallMachine1611Window

/-!
# What high bits can certify on machine 1611

The bound is sharp for a real input. The exceptional set contains the
projection of a real cycle and is visited by seed 4.
-/

namespace SmallMachine1611
open SmallMachineSlow SmallMachinePump

private theorem persists (d y n : Nat) (h : 16384 ≤ y / 2^d) :
    16384 ≤ run 1611 y n / 2^d := by
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _),
    show 16384 * 2^d = 2^(14+d) by rw [Nat.pow_add]] at h ⊢
  exact floor_run _ _ _ h

/-- The actual input may have arbitrarily many bits under the window.
If its rank is positive, growth occurs by that many ticks. -/
theorem deadline (d n x : Nat) (lo : 8192 ≤ x / 2^d) (hi : x / 2^d < 16384)
    (hr : rank (x / 2^d) ≠ 0) (hn : rank (x / 2^d) ≤ n) :
    16384 ≤ run 1611 x n / 2^d := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    obtain ⟨q,hq⟩ := project_tick x d
    have step := (descent _ lo hi).2 q
    rw [← hq] at step
    rw [Nat.add_comm, run_add]
    change 16384 ≤ run 1611 (tick 1611 x) n / 2^d
    by_cases high : 16384 ≤ tick 1611 x / 2^d
    · exact persists _ _ _ high
    obtain ⟨lb,r⟩ := step.resolve_left high
    obtain ⟨ne,lt⟩ := r.resolve_left hr
    exact ih _ lb (Nat.lt_of_not_ge high) ne (by omega)

theorem growth_in_16 (d x : Nat) (lo : 8192 ≤ x / 2^d) (hi : x / 2^d < 16384)
    (hr : rank (x / 2^d) ≠ 0) : 2^(14+d) ≤ run 1611 x 16 := by
  have h := deadline d 16 x lo hi hr (descent _ lo hi).1
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)] at h
  rw [Nat.pow_add]
  exact h

/- The structural scanner avoids costly evaluation of well-founded recursion.
Every input to a tick is checked to fit in the allotted number of wires. -/
private def readBits : Nat → State → Nat → Nat
  | 0, q, _ => flush 1611 q
  | n+1, q, x => out 1611 q (low x) + 2 * readBits n (next 1611 q (low x)) (x/2)

private theorem readBits_eq (n : Nat) (q : State) (x : Nat) (h : x < 2^n) :
    readBits n q x = scan 1611 q x := by
  induction n generalizing q x with
  | zero =>
    rw [Nat.pow_zero] at h
    rw [show x = 0 by omega, readBits, scan_zero]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rw [readBits, scan_step (by decide : Flushes 1611), ih _ _ (by omega)]

private def replay (w : Nat) : Nat → Nat → Nat → Bool
  | 0, x, y => x == y
  | t+1, x, y => decide (x < 2^w) && replay w t (readBits w 0 x / 2) y

private theorem verified {w t x y : Nat} (h : replay w t x y = true) :
    run 1611 x t = y := by
  induction t generalizing x with
  | zero => simpa [run,replay] using h
  | succ t ih =>
    rw [replay,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [Nat.add_comm,run_add]
    change run 1611 (scan 1611 0 x / 2) t = y
    rw [← readBits_eq w _ _ h.1]
    exact ih h.2

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem sharp :
    rank (49064 / 2^2) = 16 ∧ run 1611 49064 15 = 52567 ∧ run 1611 49064 16 = 108884 :=
  ⟨last, verified (w := 16) (by decide +kernel), verified (w := 16) (by decide +kernel)⟩

theorem seed_four :
    Escapes 1611 4 ↔ ∀ t, ∃ n, ¬ marker (run 1611 4 (t + 4*n)) := by
  have e : run 1611 4 15 = 106 := verified (w := 7) (by decide +kernel)
  exact escape_iff 4 ⟨15,by omega⟩

/-- The same top 14 bits admit a true periodic continuation and the
different continuation taken by 4. This is a collision of the projection. -/
theorem shared_window :
    run 1611 4 257 / 2^50 = 9479 ∧ run 1611 4 258 / 2^50 = 14220 ∧
    18959 / 2 = (9479 : Nat) ∧ tick 1611 18959 / 2 = 14212 ∧
    run 1611 18959 8 = 18959 ∧ rank 9479 = 0 := by
  have e : run 1611 4 257 = 10673405895414907355 := verified (w := 64) (by decide +kernel)
  rw [show run 1611 4 258 = tick 1611 (run 1611 4 257) from rfl, e]
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide +kernel,
    verified (w := 15) (by decide +kernel),by decide +kernel⟩

/-- At the window actually reached from 4 there is an infinite path
of the free-state graph staying at fixed width. It can follow the top
of the orbit of 18959. The path is already wrong on the next tick. -/
theorem abstract_delay :
    ∃ w : Nat → Nat, w 0 = run 1611 4 257 / 2^50 ∧ w 1 ≠ run 1611 4 258 / 2^50 ∧
      (∀ t, 8192 ≤ w t ∧ w t < 16384) ∧
      ∀ t, ∃ q, w (t+1) = scan 1611 q (w t) / 2 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,_⟩ := shared_window
  refine ⟨fun t => run 1611 18959 t / 2, h₂.trans h₀.symm, ?_, ?_, ?_⟩
  · change tick 1611 18959 / 2 ≠ _
    rw [h₃,h₁]
    decide
  · intro t
    have back (n : Nat) : run 1611 18959 (8*n) = 18959 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Nat.mul_succ,run_add,ih,h₄]
    have lo := floor_run 18959 14 t (by decide)
    have hi : run 1611 18959 t < 2^15 := by
      apply Nat.lt_of_not_ge
      intro big
      have e := floor_run _ _ (8*t-t) big
      rw [← run_add, Nat.add_sub_of_le (by omega : t ≤ 8*t), back] at e
      exact (by decide : ¬ 2^15 ≤ 18959) e
    dsimp only
    omega
  · exact fun t => project_tick (run 1611 18959 t) 1

end SmallMachine1611
