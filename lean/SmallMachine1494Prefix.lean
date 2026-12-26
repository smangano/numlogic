import SmallMachine1494Psi
import SmallMachine1494Top

/-!
# Reading earlier rows at a higher column on 1494

At absolute column n and tick t ≤ n, the part of the row reaching
this column starts at bit n−t of the current integer. Its value is
the first t scans acting on the part of the input above the cut.
An empty upper part of the initial input thus gives a zero test on
prefix scans for the entire history of the top edge.
-/

namespace SmallMachine1494Psi
open SmallMachineSlow SmallMachineGrowth SmallMachine1494Top

private theorem feed_length (w : List State) (b : Nat) :
    (feed 1494 w b).1.length = w.length := by
  induction w generalizing b with
  | nil => rfl
  | cons q w ih => simp only [feed, List.length_cons, ih]

theorem length_start (x n : Nat) : (start 1494 x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [start, List.length_append, feed_length, List.length_singleton, ih]

private theorem feed_take (w : List State) (b t : Nat) :
    (feed 1494 w b).1.take t = (feed 1494 (w.take t) b).1 := by
  induction w generalizing b t with
  | nil => simp [feed]
  | cons q w ih =>
    cases t with
    | zero => rw [List.take_zero, List.take_zero]; rfl
    | succ t => simp only [feed, List.take_succ_cons, ih]

private theorem cut_shift (w : List State) (a : Nat) :
    stack 1494 (feed 1494 w (a%2)).1 (a/2) = stack 1494 w a / 2 := by
  have e := stack_step (by decide +kernel : Flushes 1494) w a
  have b := feed_bit 1494 w (a%2) (Nat.mod_lt _ (by decide))
  omega

theorem probe_take (x n t : Nat) (ht : t ≤ n) :
    stack 1494 ((start 1494 x n).take t) (x / 2^n) = run 1494 x t / 2^(n-t) := by
  induction n with
  | zero =>
    rw [show t = 0 by omega, run, List.take_zero, stack]
  | succ n ih =>
    by_cases last : t = n+1
    · subst t
      have e := start_eq (by decide +kernel : Flushes 1494) x 0 (n+1)
      simp only [Nat.mul_zero, Nat.add_zero] at e
      rw [List.take_of_length_le (by rw [length_start]; exact Nat.le_refl _), Nat.sub_self, Nat.pow_zero,
        Nat.div_one, e]
    have le : t ≤ n := by omega
    rw [start, List.take_append_of_le_length (by rw [feed_length, length_start]; exact le),
      feed_take, Nat.pow_succ, ← Nat.div_div_eq_div_mul, cut_shift, ih le,
      Nat.div_div_eq_div_mul, show n + 1 - t = n - t + 1 by omega, Nat.pow_succ]

theorem before_probe {x n t : Nat} (hx : x < 2^n) (ht : t ≤ n) :
    stack 1494 ((start 1494 x n).take t) 0 = run 1494 x t / 2^(n-t) := by
  simpa only [Nat.div_eq_of_lt hx] using probe_take x n t ht

private theorem feed_last (w : List State) (b : Nat) :
    (feed 1494 (w ++ [0]) b).1 =
      (feed 1494 w b).1 ++ [next 1494 0 (low (feed 1494 w b).2)] := by
  induction w generalizing b with
  | nil => rfl
  | cons q w ih => simp only [List.cons_append, feed, ih]

theorem raws_column {x n : Nat} (hx : x < 2^n) (k : Nat) :
    raws (start 1494 x n ++ [0]) k = start 1494 x (n+k) ++ [0] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have lt : x < 2^(n+k) := Nat.lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    rw [raws_succ, ih, raw, feed_last, ← Nat.add_assoc, start,
      Nat.div_eq_of_lt lt, Nat.zero_mod]

theorem real_clear {x n : Nat} (hx : x < 2^n) (t k : Nat) (ht : t ≤ n+k) :
    (∀ j ≤ t, stack 1494 ((raws (start 1494 x n ++ [0]) k).take j) 0 = 0) ↔
    (∀ j ≤ t, width (run 1494 x j) + j ≤ n+k) := by
  have lt : x < 2^(n+k) := Nat.lt_of_lt_of_le hx
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  rw [raws_column hx]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [List.take_append_of_le_length (by rw [length_start]; omega),
    before_probe lt (by omega), Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _), ← width_le_iff]
  omega

end SmallMachine1494Psi
