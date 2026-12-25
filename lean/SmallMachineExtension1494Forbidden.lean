import SmallMachine1494Gap
import SmallMachineExtension1494Factors

/-!
# A forbidden ending and a forbidden factor for table 1494

An output CBBA requires a B, two As and a non-A in the preceding
column. The gap of three between those marks is impossible. A terminal
CBB is a separate case, since the extra start A is not an emitted letter.
-/

namespace SmallMachine1494.Extensions
open SmallMachineSlow SmallMachineGrowth SmallMachine1494Gap

private theorem feed_final (w : List State) (b : Nat) :
    (feed 1494 (w ++ [0]) b).1 =
      (feed 1494 w b).1 ++ [next 1494 0 (low (feed 1494 w b).2)] := by
  induction w generalizing b with
  | nil => rfl
  | cons q w ih => simp only [List.cons_append, feed, ih]

private theorem avoid_feed (p s : List State) (w : List State) (b : Nat) (i : Clock)
    (hw : Valid i w) : (feed 1494 w b).1 ≠ p ++ [2,1,1,0] ++ s := by
  induction p generalizing w b i with
  | cons q p ih =>
    cases w with
    | nil => simp [feed]
    | cons a w =>
      intro h
      simp only [feed, List.cons_append, List.cons.injEq] at h
      exact ih w _ _ hw.2 h.2
  | nil =>
    intro h
    rcases w with _ | ⟨r, _ | ⟨t, _ | ⟨u, _ | ⟨v, w⟩⟩⟩⟩ <;>
      simp only [List.nil_append, List.cons_append, feed, List.cons.injEq,
        reduceCtorEq, and_false] at h
    have preimage : ∀ (a c d e : State) (j : Bit),
        (feed 1494 [a,c,d,e] j.val).1 = [2,1,1,0] →
        a = 1 ∧ c = 0 ∧ d = 0 ∧ e ≠ 0 := by decide +kernel
    obtain ⟨rfl, rfl, rfl, ne⟩ := preimage r t u v (low b) (by
      simp only [feed, List.cons.injEq, and_true, low, Nat.mod_mod]
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
    have gap := Valid.gap [] w 1 v 2 hw (by decide) ne
    simp at gap

/-- CBBA cannot occur anywhere, including at the end of a real column. -/
theorem no_cbba (x n : Nat) (p s : List State) :
    start 1494 x n ≠ p ++ [2,1,1,0] ++ s := by
  cases n with
  | zero =>
    intro e
    have h := congrArg List.length e
    simp [start] at h
  | succ n =>
    rw [start, ← feed_final]
    exact avoid_feed _ _ _ _ _ (valid_column x n)

private theorem column_length_aux (x n : Nat) : (start 1494 x n).length = n := by
  have len (w : List State) (b : Nat) : (feed 1494 w b).1.length = w.length := by
    induction w generalizing b with
    | nil => rfl
    | cons q w ih => simp only [feed, List.length_cons, ih]
  induction n with
  | zero => rfl
  | succ n ih => rw [start, List.length_append, len, ih]; rfl

/-- The suffix CBB is absent from all padded width-three columns. -/
theorem no_cbb_end (x n : Nat) (p : List State) :
    start 1494 x n ≠ p ++ [2,1,1] := by
  intro h
  have len := column_length_aux x n
  rw [h, List.length_append] at len
  change p.length + 3 = n at len
  subst n
  obtain ⟨y, hy, e⟩ := suffix_column x p.length 3
  rw [h, List.drop_left] at e
  have small : ∀ a : Fin 8, start 1494 a.val 3 ≠ [2,1,1] := by decide +kernel
  exact small ⟨y,hy⟩ e.symm

end SmallMachine1494.Extensions
