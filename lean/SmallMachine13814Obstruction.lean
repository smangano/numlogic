import SmallMachine13820

/-!
# Why the 13820 entry condition cannot transfer to 13814

The cycle through 298 avoids the entire two-zero family, even if one
removes the deadline for entering it. See the board entry of 23 December
2026 at 00:06 UTC. The tests use the actual integer scanner.
-/

namespace SmallMachine13814
open SmallMachineSlow
open SmallMachine13820 (Sparse ones M W D)
open SmallMachinePump (run_add)
open SmallMachineRegular (width)

/-- Read from low to high, with z zeros already seen and a ones since
the last zero. Require at most two zeros and odd spacing between them. -/
private def checkSpacing (x z a : Nat) : Bool :=
  if x = 0 then true
  else if x%2 = 1 then checkSpacing (x/2) z (a+1)
  else if z = 0 ∨ (z = 1 ∧ a%2 = 1) then checkSpacing (x/2) (z+1) 0
  else false
termination_by x
decreasing_by all_goals omega

private theorem check_ones (n x z a : Nat) :
    checkSpacing (ones n x) z a = checkSpacing x z (a+n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [ones, checkSpacing, if_neg (by omega), if_pos (by omega),
      show (1 + 2 * ones n x)/2 = ones n x by omega, ih,
      show a + 1 + n = a + (n+1) by omega]

private theorem check_zero (x z a : Nat) (ok : z = 0 ∨ (z = 1 ∧ a%2 = 1)) :
    checkSpacing (2*x) z a = checkSpacing x (z+1) 0 := by
  by_cases hx : x = 0
  · subst x
    simp [checkSpacing]
  rw [checkSpacing, if_neg (by omega), if_neg (by omega), if_pos ok,
    show 2*x/2 = x by omega]

private theorem sparse_passes {x : Nat} (h : Sparse x) : checkSpacing x 0 0 = true := by
  cases h with
  | bare n => rw [M, check_ones, checkSpacing, if_pos rfl]
  | single a c =>
    rw [W, check_ones, check_zero _ _ _ (by omega), M, check_ones,
      checkSpacing, if_pos rfl]
  | double a b c hb =>
    rw [D, check_ones, check_zero _ _ _ (by omega), W, check_ones,
      check_zero _ _ _ (by omega), M, check_ones, checkSpacing, if_pos rfl]

/-- No amount of extra time suffices to reach the old entry family. -/
theorem not_sparse_298 (t : Nat) : ¬ Sparse (run 13814 298 t) := by
  have cycle : run 13814 298 6 = 298 := by decide +kernel
  have miss : ∀ i : Fin 6, checkSpacing (run 13814 298 i.val) 0 0 = false := by
    decide +kernel
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < 6
    · intro h
      exact Bool.false_ne_true ((miss ⟨t, ht⟩).symm.trans (sparse_passes h))
    rw [show t = 6 + (t-6) by omega, run_add, cycle]
    exact ih (t-6) (by omega)

/-- The all-ones word 255 starts inside the old family and immediately
leaves it. At its original width in ticks it is outside again. -/
theorem obstruction_255 :
    Sparse 255 ∧ ¬ Sparse (tick 13814 255) ∧ ¬ Sparse (run 13814 255 (width 255)) := by
  refine ⟨Sparse.bare 8, ?_, ?_⟩
  · intro h
    have : checkSpacing (tick 13814 255) 0 0 = false := by decide +kernel
    exact Bool.false_ne_true (this.symm.trans (sparse_passes h))
  · intro h
    have : checkSpacing (run 13814 255 (width 255)) 0 0 = false := by decide +kernel
    exact Bool.false_ne_true (this.symm.trans (sparse_passes h))

/-- The 13820 six-tick law fails already for the admissible pair (7, 1). -/
theorem obstruction_six :
    run 13814 (W 7 1) 6 = 1013 ∧ run 13814 (W 7 1) 6 ≠ W 1 7 := by
  decide +kernel

end SmallMachine13814
