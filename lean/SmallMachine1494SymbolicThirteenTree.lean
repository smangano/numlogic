import SmallMachine1494SymbolicTree
import SmallMachine1494SymbolicFilter15Table
import SmallMachine1494SymbolicCoreWord
import SmallMachine1494SymbolicDetTransfer

/-!
# Depth fifteen with one deterministic coloring on the whole path

Every non-expired leaf must fail the depth test, exhibit twelve
incompatible cuts, or contain the common block. We only need to try
three offsets. If they miss a block the leaf check will fail.
-/

namespace SmallMachine1494Symbolic.Thirteen
open SmallMachine1494Lift WithReturns

abbrev Tree := WithReturns.Tree

def block : List Tag := Twelve.core.take 67

def reject (w : List Tag) (cuts : List Nat) : Bool :=
  Crossing.reject step15 18 11 w cuts ||
    [0,3,6].any (fun i => block.isPrefixOf (w.drop i))

abbrev test : Test :=
  ⟨16, 15, fun w => WordColorable w 15 11 ∧ DeterministicColors w 15 11,
    fun h sub => ⟨h.1.segment sub (Nat.le_refl _), h.2.segment sub (Nat.le_refl _)⟩, reject⟩
abbrev Safe := WithReturns.Safe test
abbrev FilterOK := (∀ {w : List Tag}, LiftDepth 15 w → w.foldl step15 0 ≠ 18) ∧
  ¬ DeterministicColors block 14 11

theorem valid (filter : FilterOK) : Valid test := by
  intro w cuts ok live paint
  change reject w cuts = true at ok
  rw [reject, Bool.or_eq_true] at ok
  rcases ok with conflict | factor
  · exact Crossing.reject_sound filter.1 conflict live paint.1
  · obtain ⟨i, _, pre⟩ := List.any_eq_true.mp factor
    have sub := (List.isPrefixOf_iff_prefix.mp pre).isInfix.trans (List.drop_suffix i w).isInfix
    exact filter.2 (paint.2.segment sub (by decide))

theorem sound (filter : FilterOK) (s : Node) (tree : Tree)
    (ok : verify test s tree = true) : Safe s :=
  WithReturns.sound test (valid filter) s tree ok

theorem join_safe (s : Node) {a b : Node} (l : Safe a) (r : Safe b)
    (ok : s.h ≤ 32768 ∧ child test s 0 = a ∧ child test s 1 = b) : Safe s :=
  WithReturns.join_safe test s l r ok

end SmallMachine1494Symbolic.Thirteen
