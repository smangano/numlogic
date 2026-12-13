import CollatzCoalescence

/-! Three comparison offsets in the exact-nine class. For each offset there
is a binary residue class where the two outer paths merge on the same clock
and the middle path ends one unit away on that clock. -/

namespace CollatzDensityGuards

open CollatzDescent CollatzRunDescent

structure Witness where
  start : Nat
  steps : Nat
  odds : Nat
  guardEnd : Nat
  middleEnd : Nat

def witness : Fin 3 → Witness
  | 0 => ⟨10467, 36, 13, 2, 1⟩
  | 1 => ⟨5720, 39, 15, 2, 1⟩
  | _ => ⟨11400, 37, 13, 1, 2⟩

def offset (r : Fin 3) := 9842 + 19683 * r.val

abbrev Path (start steps odds finish : Nat) : Prop :=
  iterate start steps = finish ∧ oddCount start steps = odds

set_option maxRecDepth 4096 in
/-- The outer seeds are separated by 3^10. All three use the same odd count. -/
theorem guard_witnesses : ∀ r : Fin 3, let w := witness r
    Path w.start w.steps w.odds w.guardEnd ∧
    Path (w.start + offset r) w.steps w.odds w.middleEnd ∧
    Path (w.start + 59049) w.steps w.odds w.guardEnd ∧
    w.middleEnd ≠ w.guardEnd := by decide +kernel

private theorem lift_path {x t p y : Nat} (path : Path x t p y) (q : Nat) :
    Path (x + 2^t*q) t p (y + 3^p*q) := by
  unfold Path
  rw [iterate_add_pow_mul, oddCount_add_pow_mul, path.1, path.2]
  exact ⟨rfl, rfl⟩

/-- The common higher bits translate all three endpoints by the same amount.
The middle endpoint stays distinct from the shared endpoint of the guards. -/
theorem lifted_guards (r : Fin 3) (q : Nat) : let w := witness r
    let inputShift := 2^w.steps*q
    let outputShift := 3^w.odds*q
    Path (w.start + inputShift) w.steps w.odds (w.guardEnd + outputShift) ∧
    Path (w.start + offset r + inputShift) w.steps w.odds (w.middleEnd + outputShift) ∧
    Path (w.start + 59049 + inputShift) w.steps w.odds (w.guardEnd + outputShift) ∧
    w.middleEnd + outputShift ≠ w.guardEnd + outputShift := by
  obtain ⟨left, middle, right, distinct⟩ := guard_witnesses r
  exact ⟨lift_path left q, lift_path middle q, lift_path right q,
    fun eq => distinct (Nat.add_right_cancel eq)⟩

end CollatzDensityGuards
