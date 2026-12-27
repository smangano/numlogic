import SmallMachine1494SymbolicWalk
import SmallMachine1494SymbolicClique

/-!
# Exhaustion of the two controlled choices on 1494

A node records the reversed prefix, current row, next threshold and
remaining ticks. A cut list certifies rejection of the prefix. The only
other stop is an expired clock before the final threshold. An internal
node must still be below the goal and must account for both choices.
In particular, returning to row zero does not end a branch. The
separate RecordTree checker uses restart to restrict to positive walks.
-/

namespace SmallMachine1494Symbolic.WithReturns
open SmallMachineSlow SmallMachine1494Free SmallMachine1494Lift

/-- Each replay fixes a deadline, depth and hereditary coloring condition.
A leaf may reject a prefix only if that condition or liftability fails. -/
structure Test where
  gap : Nat
  depth : Nat
  paint : List Tag → Prop
  segment : ∀ {w a}, paint w → a <:+: w → paint a
  reject : List Tag → List Nat → Bool

def Valid (t : Test) : Prop :=
  ∀ {w cuts}, t.reject w cuts = true → LiftDepth t.depth w →
    t.paint w → False

structure Node where
  rev : List Tag
  x : Nat
  h : Nat
  f : Nat
  deriving DecidableEq

variable (p : Test)

def child (s : Node) (b : Bit) : Node :=
  let y := g (state b) s.x
  ⟨tag (low s.x) b :: s.rev, y, if s.h ≤ y then 2*s.h else s.h,
    if s.h ≤ y then p.gap else s.f-1⟩

def Safe (s : Node) : Prop :=
  ∀ u, Walk p.gap (2^p.depth) s.x s.h s.f u → LiftDepth p.depth (s.rev.reverse ++ u) →
    p.paint (s.rev.reverse ++ u) → False

theorem fork_safe (s : Node) (below : s.h ≤ 2^p.depth)
    (left : Safe p (child p s 0)) (right : Safe p (child p s 1)) : Safe p s := by
  intro u walk valid paint
  cases u with
  | nil => exact Nat.not_lt_of_ge below walk
  | cons t u =>
    have branch (b : Bit) : Safe p (child p s b) := by
      rcases (show ∀ a : Bit, a = 0 ∨ a = 1 by decide) b with rfl | rfl
      · exact left
      · exact right
    rw [Walk] at walk
    have label := (show ∀ (a : Bit) (t : Tag), a = parity t → tag a (choice t) = t
      by decide) _ t walk.1
    have eq : (child p s (choice t)).rev.reverse ++ u = s.rev.reverse ++ t :: u := by
      simp [child, label]
    exact branch (choice t) u walk.2.2.2 (eq.symm ▸ valid) (eq.symm ▸ paint)

/-- When replay is split into subtrees, check the entire starting
node of each subtree against the corresponding computed successor. -/
theorem join_safe (s : Node) {a b : Node} (l : Safe p a) (r : Safe p b)
    (ok : s.h ≤ 2^p.depth ∧ child p s 0 = a ∧ child p s 1 = b) : Safe p s :=
  fork_safe p s ok.1 (ok.2.1.symm ▸ l) (ok.2.2.symm ▸ r)

inductive Tree where
  | stop (cuts : List Nat)
  | fork (left right : Tree)

def verify (s : Node) : Tree → Bool
  | .stop cuts => (decide (s.h ≤ 2^p.depth) && s.f == 0) || p.reject s.rev.reverse cuts
  | .fork a b => decide (s.h ≤ 2^p.depth) && verify (child p s 0) a && verify (child p s 1) b

theorem sound (check : Valid p) (s : Node) (tree : Tree)
    (ok : verify p s tree = true) : Safe p s := by
  induction tree generalizing s with
  | fork a b ia ib =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact fork_safe p s ok.1.1 (ia _ ok.1.2) (ib _ ok.2)
  | stop cuts =>
    intro u walk valid paint
    simp only [verify, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    rcases ok with ⟨below, expired⟩ | bad
    · cases u with
      | nil => exact Nat.not_lt_of_ge below walk
      | cons t ts => exact (Nat.ne_of_gt walk.2.2.1) expired
    · have sub : s.rev.reverse <:+: s.rev.reverse ++ u := ⟨[],u,rfl⟩
      exact check bad (valid.segment sub) (p.segment paint sub)

end SmallMachine1494Symbolic.WithReturns

namespace SmallMachine1494Symbolic.Eleven
open SmallMachine1494Lift WithReturns

abbrev Tree := WithReturns.Tree
abbrev test : Test :=
  ⟨13, 12, fun w => WordColorable w 12 9, fun h sub => h.segment sub (Nat.le_refl _), reject⟩
abbrev Safe := WithReturns.Safe test
abbrev FilterOK := ∀ {w : List Tag}, LiftDepth 12 w → w.foldl step12 0 ≠ 15

theorem sound (filter : FilterOK) (s : Node) (tree : Tree)
    (ok : verify test s tree = true) : Safe s :=
  WithReturns.sound test (fun ok valid paint => reject_sound filter ok valid paint) s tree ok

theorem join_safe (s : Node) {a b : Node} (l : Safe a) (r : Safe b)
    (ok : s.h ≤ 4096 ∧ child test s 0 = a ∧ child test s 1 = b) : Safe s :=
  WithReturns.join_safe test s l r ok

end SmallMachine1494Symbolic.Eleven
