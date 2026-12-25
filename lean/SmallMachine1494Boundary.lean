import SmallMachine1494Strip

/-!
# The moving boundary of a four-cell strip on 1494

We use Claude's suffix observation from the 25 December 2026, 17:06 UTC
review. The scanner list `start` omits the constant final A. At width
`m + 3`, the first `m` ticks cross all four cells at the high end of the
input. The last three ticks form a fresh three-cell triangle, starting
from the bits left by the earlier ticks. Only four suffixes can result.
-/

namespace SmallMachine1494
open SmallMachineSlow SmallMachineGrowth

namespace Boundary

private theorem feed_length (w : List State) (b : Nat) :
    (feed 1494 w b).1.length = w.length := by
  induction w generalizing b with
  | nil => rfl
  | cons q w ih => simp only [feed, List.length_cons, ih]

theorem through_length (w : List State) (b : Bit) :
    (through w b).length = w.length := feed_length w b.val

private theorem feed_append (u v : List State) (b : Nat) :
    (feed 1494 (u ++ v) b).1 =
      (feed 1494 u b).1 ++ (feed 1494 v (feed 1494 u b).2).1 := by
  induction u generalizing b with
  | nil => rfl
  | cons q u ih => simp only [List.cons_append, feed, ih]

/-- The bit reaching the younger scans is the one left by the older scans. -/
private theorem through_append (u v : List State) (b : Bit) :
    ∃ c : Bit, through (u ++ v) b = through u b ++ through v c := by
  exact ⟨⟨_, feed_bit 1494 u b.val b.isLt⟩, feed_append u v b.val⟩

private theorem start_step (x n : Nat) :
    start 1494 x (n+1) = through (start 1494 x n ++ [0]) (low (x / 2^n)) := by
  rw [through, feed_append]
  rfl

private theorem start_length (x n : Nat) :
    (start 1494 x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [start_step, through_length, List.length_append, ih]; rfl

private def extend (v : List State) (b : Bit) := through (v ++ [0]) b

/-- Any split of a column persists into the next column, with one extra
scanner in the suffix. -/
private theorem extend_split {x n : Nat} {u v : List State}
    (h : start 1494 x n = u ++ v) :
    ∃ b c : Bit, start 1494 x (n+1) = through u b ++ extend v c := by
  rw [start_step, h, List.append_assoc]
  exact ⟨_, through_append _ _ (low (x / 2^n))⟩

def tails : List (List State) :=
  [[0, 0, 0], [0, 2, 1], [1, 1, 1], [2, 0, 0]]

theorem tails_length : tails.length = 4 := rfl

private theorem three_bits :
    ∀ a b c : Bit, extend (extend (extend [] a) b) c ∈ tails := by decide +kernel

/-- The first part of a real column is emitted by four complete cells.
All remaining letters lie in a suffix drawn from the four choices above. -/
theorem split_column (x m : Nat) :
    ∃ (w : List State) (a b c d : Bit) (v : List State),
      w.length = m ∧ v ∈ tails ∧
      start 1494 x (m+3) = through (through (through (through w a) b) c) d ++ v := by
  have init : ∃ (w : List State) (a : Bit),
      w.length = m ∧ start 1494 x m = through w a ++ [] := by
    cases m with
    | zero => exact ⟨[], 0, rfl, rfl⟩
    | succ k =>
      refine ⟨start 1494 x k ++ [0], low (x / 2^k), ?_, ?_⟩
      · rw [List.length_append, start_length]; rfl
      · rw [List.append_nil, start_step]
  obtain ⟨w, a, hw, ha⟩ := init
  obtain ⟨b, i, hb⟩ := extend_split ha
  obtain ⟨c, j, hc⟩ := extend_split hb
  obtain ⟨d, k, hd⟩ := extend_split hc
  exact ⟨w, a, b, c, d, _, hw, three_bits i j k, hd⟩

end Boundary
end SmallMachine1494
