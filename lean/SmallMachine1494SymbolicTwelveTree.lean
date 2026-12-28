import SmallMachine1494SymbolicTree
import SmallMachine1494SymbolicWideTable
import SmallMachine1494SymbolicCoreWord

/-!
# The record tree at depth fourteen

The same two-control checker as at depth twelve now has a second way
of refuting a coloring. A prefix ending in the 69-label word inherits
its obstruction even if it has no set of eleven incompatible cuts.
-/

namespace SmallMachine1494Symbolic.Twelve
open SmallMachine1494Lift WithReturns

abbrev Tree := WithReturns.Tree

def reject (w : List Tag) (cuts : List Nat) : Bool :=
  Crossing.reject step14 18 10 w cuts || core.isSuffixOf w

abbrev test : Test :=
  ⟨14, 14, fun w => WordColorable w 14 10, fun h sub => h.segment sub (Nat.le_refl _), reject⟩
abbrev Safe := WithReturns.Safe test
abbrev FilterOK := (∀ {w : List Tag}, LiftDepth 14 w → w.foldl step14 0 ≠ 18) ∧
  ¬ WordColorable core 14 10

theorem valid (filter : FilterOK) : Valid test := by
  intro w cuts ok live paint
  change reject w cuts = true at ok
  rw [reject, Bool.or_eq_true] at ok
  rcases ok with conflict | suffix
  · exact Crossing.reject_sound filter.1 conflict live paint
  · have sub := (List.isSuffixOf_iff_suffix.mp suffix).isInfix
    exact filter.2 (paint.segment sub (Nat.le_refl _))

theorem sound (filter : FilterOK) (s : Node) (tree : Tree)
    (ok : verify test s tree = true) : Safe s :=
  WithReturns.sound test (valid filter) s tree ok

theorem join_safe (s : Node) {a b : Node} (l : Safe a) (r : Safe b)
    (ok : s.h ≤ 16384 ∧ child test s 0 = a ∧ child test s 1 = b) : Safe s :=
  WithReturns.join_safe test s l r ok

end SmallMachine1494Symbolic.Twelve
