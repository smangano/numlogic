import SmallMachine1494SymbolicThirteenTree
import SmallMachine1494SymbolicWideTable

/-!
# Two lists of cuts exclude eleven deterministic colors

All eight exceptional leaves contain the same 67 labels. Even depth
fourteen suffices here. The first list has just four pairs for which
the splice test does not supply an inequality. At three pairs a
repeated two-label string propagates equality into a forbidden splice.
At the fourth, equal colors at 22 and 52 would also identify 23 and 53,
which supplies the three missing inequalities in the second list.

Indices count labels already read, starting at zero. The two finite
checks below need no facts about DFA minimization or SAT solving.
-/

namespace SmallMachine1494Symbolic.Thirteen
open SmallMachine1494Lift

theorem block_length : block.length = 67 := by decide +kernel

private def failed (i j : Nat) : Bool :=
  (block.drop j).foldl step14 ((block.take i).foldl step14 0) == 18

private def edge (i j : Nat) : Bool :=
  i ≤ block.length && j ≤ block.length && (failed i j || failed j i)

private def first (i : Nat) : Nat :=
  [21,22,28,36,37,38,48,49,50,51,52,53].getD i 0

private def second (i : Nat) : Nat :=
  [22,23,28,32,35,38,39,48,50,51,57,59].getD i 0

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

private theorem first_test : ∀ a b : Fin 12, a < b →
    let i := first a.val
    let j := first b.val
    edge i j = true ∨ (i = 22 ∧ j = 52) ∨ (i = 36 ∧ j = 38) ∨
      (i = 50 ∧ j = 52) ∨ (i = 51 ∧ j = 53) := by decide +kernel

private theorem second_test : ∀ a b : Fin 12, a < b →
    let i := second a.val
    let j := second b.val
    edge i j = true ∨ (i = 22 ∧ j = 23) ∨ (i = 22 ∧ j = 59) ∨
      (i = 23 ∧ j = 39) := by decide +kernel

private theorem repeat_color (c : Nat → Fin 11) (xs : Nat → Nat) :
    ∃ a b : Fin 12, a < b ∧ c (xs a.val) = c (xs b.val) := by
  obtain ⟨i,j,lt,bound,same⟩ := Recognizer.collision 11 (fun k => (c (xs k)).val)
    (fun k => (c (xs k)).isLt)
  exact ⟨⟨i,by omega⟩, ⟨j,by omega⟩, lt, Fin.ext same⟩

theorem block_not_eleven (filter : ∀ {w : List Tag}, LiftDepth 14 w → w.foldl step14 0 ≠ 18) :
    ¬ DeterministicColors block 14 11 := by
  rintro ⟨c,rule,splice⟩
  have directed (i j : Nat) (hi : i ≤ block.length) (hj : j ≤ block.length)
      (same : c i = c j) : failed i j ≠ true := by
    intro bad
    apply filter (splice i j hi hj same)
    rw [List.foldl_append]
    exact eq_of_beq bad
  have apart (i j : Nat) (h : edge i j = true) : c i ≠ c j := by
    intro same
    simp only [edge, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h.2.elim (directed i j h.1.1 h.1.2 same) (directed j i h.1.2 h.1.1 same.symm)
  have special : c 22 ≠ c 52 := by
    intro h
    have next : c 23 = c 53 := rule 22 52 (by decide) (by decide) h (by decide)
    obtain ⟨a,b,lt,same⟩ := repeat_color c second
    rcases second_test a b lt with e | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩
    · exact apart _ _ e same
    · rw [i,j] at same
      exact apart 22 53 (by decide +kernel) (same.trans next)
    · rw [i,j] at same
      exact apart 52 59 (by decide +kernel) (h.symm.trans same)
    · rw [i,j] at same
      exact apart 53 39 (by decide +kernel) (next.symm.trans same)
  obtain ⟨a,b,lt,same⟩ := repeat_color c first
  rcases first_test a b lt with e | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩
  · exact apart _ _ e same
  · rw [i,j] at same
    exact special same
  · rw [i,j] at same
    have h := rule 36 38 (by decide) (by decide) same (by decide)
    have h' := rule 37 39 (by decide) (by decide) h (by decide)
    exact apart 36 40 (by decide +kernel) (same.trans h')
  · rw [i,j] at same
    have h := rule 50 52 (by decide) (by decide) same (by decide)
    have h' := rule 51 53 (by decide) (by decide) h (by decide)
    exact apart 50 54 (by decide +kernel) (same.trans h')
  · rw [i,j] at same
    have h := rule 51 53 (by decide) (by decide) same (by decide)
    have h' := rule 52 54 (by decide) (by decide) h (by decide)
    exact apart 51 55 (by decide +kernel) (same.trans h')

end SmallMachine1494Symbolic.Thirteen
