import SmallMachine1494Strip15Sound
import SmallMachine1494Strip15Eval

/-!
# The improved merging bound for every width on 1494

Claude's fifteen-cell automaton bounds the number of prefixes. The exact
count of padded fourteen-letter endings replaces the crude factor 3^14.
The only native evaluation is Strip15.verified, in the slow library.
-/

namespace SmallMachine1494
open SmallMachineSlow SmallMachineGrowth

theorem prefix15 : Improved.PrefixBound Endings.tails :=
  Strip15.replay_sound Strip15.verified

/-- At n = m+14, keep the exact factor 291 · 155.65 on the prefix. -/
theorem merging15_exact (m : Nat) :
    100 * C (m+14) * 10000^m ≤ 291 * 15565 * 15159^m :=
  Improved.merging_exact _ Endings.tails_length prefix15 m

/-- C(n) ≤ 134 · 1.5159^n for every n. -/
theorem merging15 (n : Nat) : C n * 10000^n ≤ 134 * 15159^n :=
  Improved.merging _ Endings.tails_length prefix15 n

/-- Use whichever strip bound is smaller. -/
theorem merging_best (n : Nat) :
    5 * C n * 10000^n ≤ min (18 * 17630^n) (670 * 15159^n) := by
  apply Nat.le_min.mpr
  constructor
  · have h := Nat.mul_le_mul_right (10^n) (merging n)
    rw [Nat.mul_assoc, Nat.mul_assoc 18, ← Nat.mul_pow, ← Nat.mul_pow] at h
    exact h
  · rw [Nat.mul_assoc, show 670 = 5 * 134 by decide, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (merging15 n)

/-- Count distinct rows after n ticks even with shorter inputs. -/
theorem rows_bound15 (n : Nat) (xs : List Nat) (nd : xs.Nodup)
    (reachable : ∀ y ∈ xs, ∃ x < 2^n, run 1494 x n = y) :
    xs.length * 10000^n ≤ 134 * 15159^n :=
  Improved.rows_bound _ Endings.tails_length prefix15 n xs nd reachable

/-- Count periodic rows whose entire cycles fit within n bits. -/
theorem periodic_rows_bound15 (n : Nat) (xs : List Nat) (nd : xs.Nodup)
    (periodic : ∀ y ∈ xs, ∃ p > 0, run 1494 y p = y)
    (confined : ∀ y ∈ xs, ∀ t, run 1494 y t < 2^n) :
    xs.length * 10000^n ≤ 134 * 15159^n :=
  Improved.periodic_rows_bound _ Endings.tails_length prefix15 n xs nd periodic confined

end SmallMachine1494
