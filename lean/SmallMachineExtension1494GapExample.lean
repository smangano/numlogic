import SmallMachine1494Boundary
import SmallMachine1494Strip
import SmallMachine1494Gap
import SmallMachineExtension1494Endings

/-!
# A common marked ending compatible with the gap rule on 1494

The gap rule admits two distinct words tied on the two-bit probes
even with arbitrarily many trailing Bs. The common ending is itself
a real column. The second prefix already fails a necessary four-cell
test at its tenth letter and cannot occur with any ending.
-/

namespace SmallMachine1494.Extensions
open SmallMachineSlow
open SmallMachineGrowth (feed stack stack_append start)
open SmallMachine1494Gap (Valid)

/-- CACBACBBBACACACB -/
def gapLeft : List State := [2,0,2,1,0,2,1,1,1,0,2,0,2,0,2,1]
/-- CACBAAABBACACAAA -/
def gapRight : List State := [2,0,2,1,0,0,0,1,1,0,2,0,2,0,0,0]

private theorem valid_Bs (k : Nat) : Valid (some 1) (List.replicate k 1) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [List.replicate_succ, Valid]
    exact ⟨rfl, ih⟩

/-- Both gap clocks read 1 at position 17. Repeated Bs keep that reading. -/
theorem gap_valid (k : Nat) :
    Valid none (gapLeft ++ List.replicate k 1) ∧
    Valid none (gapRight ++ List.replicate k 1) := by
  have h := valid_Bs k
  simp only [gapLeft, gapRight, List.cons_append, List.nil_append, Valid]
  repeat' first | exact h | constructor | rfl

/-- The last letters before the common ending are B and A. Four probes
tie but input 4 separates the pair, independently of the length of the ending. -/
theorem gap_example (k : Nat) :
    gapLeft.getLast? = some 1 ∧ gapRight.getLast? = some 0 ∧
    (∀ t < 4, stack 1494 (gapLeft ++ List.replicate k 1) t =
      stack 1494 (gapRight ++ List.replicate k 1) t) ∧
    stack 1494 (gapLeft ++ List.replicate k 1) 4 ≠
      stack 1494 (gapRight ++ List.replicate k 1) 4 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro t ht
    have table : ∀ i : Fin 4, stack 1494 gapLeft i.val =
        stack 1494 gapRight i.val := by decide +kernel
    rw [stack_append, stack_append, table ⟨t, ht⟩]
  · rw [stack_append, stack_append, (stack_injective _).ne_iff]
    decide +kernel

private theorem feed_As (k : Nat) :
    feed 1494 (List.replicate k 0) 0 = (List.replicate k 0, 0) ∧
    feed 1494 (List.replicate k 0) 1 = (List.replicate k 1, 1) := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, feed, feed,
      show out 1494 0 (low 0) = 0 by rfl, show out 1494 0 (low 1) = 1 by rfl,
      ih.1, ih.2]
    exact ⟨rfl, rfl⟩

private theorem start_As (k x : Nat) :
    start 1494 (2^k * x) k = List.replicate k 0 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [start, Nat.pow_succ, Nat.mul_assoc, ih, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
      Nat.mul_mod_right, (feed_As k).1, List.replicate_succ']
    simp only [show next 1494 0 (low 0) = 0 by decide +kernel]

/-- For a positive length the single high bit alone gives the all-B column. -/
theorem start_Bs (k : Nat) :
    start 1494 (2^k) (k+1) = List.replicate (k+1) 1 := by
  have ha := start_As k 1
  rw [Nat.mul_one] at ha
  rw [start, ha, Nat.div_self (Nat.two_pow_pos _), show 1 % 2 = 1 by rfl,
    (feed_As k).2, List.replicate_succ']
  simp only [show next 1494 0 (low 1) = 1 by decide +kernel]

private theorem stays_dead (w : List State) : w.foldl edge 29 = 29 := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.foldl_cons, dead_edge, ih]

/-- Already the first ten letters of the right prefix hit the dead
node. These positions pass through four cells even with no ending. -/
theorem gap_no_right (x n : Nat) (s : List State) :
    start 1494 x n ≠ gapRight ++ s := by
  intro eq
  have len := start_length x n
  rw [eq, List.length_append, show gapRight.length = 16 by rfl] at len
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨w, a, b, c, d, v, hw, _, real⟩ := Boundary.split_column x m
  let u := through (through (through (through w a) b) c) d
  have hu : 10 ≤ u.length := by
    simp only [u, Boundary.through_length, hw]
    omega
  have pre : u.take 10 = gapRight.take 10 := by
    have same := congrArg (List.take 10) (real.symm.trans eq)
    rw [List.take_append_of_le_length hu, List.take_append_of_le_length
      (by decide +kernel : 10 ≤ gapRight.length)] at same
    exact same
  have live : u.foldl edge 0 ≠ 29 := strip_live w a b c d
  apply live
  rw [← List.take_append_drop 10 u, List.foldl_append, pre,
    show (gapRight.take 10).foldl edge 0 = 29 by decide +kernel, stays_dead]

/-- Even requiring the entire suffix to be the column of a real input
does not make gap validity sufficient for the boundary test. -/
theorem gap_boundary_failure (k : Nat) :
    let s := start 1494 (2^k) (k+1)
    let u := gapLeft ++ s
    let v := gapRight ++ s
    Valid none u ∧ Valid none v ∧
    (∀ t < 4, stack 1494 u t = stack 1494 v t) ∧ ¬ EndCheck u v ∧
    (∀ x n, start 1494 x n ≠ v) := by
  dsimp only
  rw [start_Bs]
  have ok := gap_valid (k+1)
  have answer := gap_example (k+1)
  refine ⟨ok.1, ok.2, answer.2.2.1, ?_, fun x n => gap_no_right x n _⟩
  intro check
  have bad := (check gapLeft gapRight (List.replicate (k+1) 1) rfl rfl
    (by decide +kernel)).1
  exact bad (by rw [List.replicate_succ', List.getLast?_concat])

end SmallMachine1494.Extensions
