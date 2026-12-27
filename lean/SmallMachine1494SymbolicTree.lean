import SmallMachine1494SymbolicWalk
import SmallMachine1494SymbolicClique

/-!
# Exhaustion of the two controlled choices on 1494

A node records the reversed prefix, current row, next threshold and
remaining ticks. A cut list certifies rejection of the prefix. The only
other stop is an expired clock before the final threshold. An internal
node must still be below the goal and must account for both choices.
In particular, returning to row zero does not end a branch.
-/

namespace SmallMachine1494Symbolic.Eleven
open SmallMachineSlow SmallMachine1494Free SmallMachine1494Lift

structure Node where
  rev : List Tag
  x : Nat
  h : Nat
  f : Nat
  deriving DecidableEq

def child (s : Node) (b : Bit) : Node :=
  let y := g (state b) s.x
  ⟨tag (low s.x) b :: s.rev, y, if s.h ≤ y then 2*s.h else s.h,
    if s.h ≤ y then 13 else s.f-1⟩

def Safe (s : Node) : Prop :=
  ∀ u, Walk 13 4096 s.x s.h s.f u → LiftDepth 12 (s.rev.reverse ++ u) →
    WordColorable (s.rev.reverse ++ u) 12 9 → False

theorem fork_safe (s : Node) (below : s.h ≤ 4096)
    (left : Safe (child s 0)) (right : Safe (child s 1)) : Safe s := by
  intro u walk valid paint
  cases u with
  | nil => exact Nat.not_lt_of_ge below walk
  | cons t u =>
    have branch (b : Bit) : Safe (child s b) := by
      rcases (show ∀ a : Bit, a = 0 ∨ a = 1 by decide) b with rfl | rfl
      · exact left
      · exact right
    rw [Walk] at walk
    have label := (show ∀ (a : Bit) (t : Tag), a = parity t → tag a (choice t) = t
      by decide) _ t walk.1
    have eq : (child s (choice t)).rev.reverse ++ u = s.rev.reverse ++ t :: u := by
      simp [child, label]
    exact branch (choice t) u walk.2.2.2 (eq.symm ▸ valid) (eq.symm ▸ paint)

/-- When replay is split into subtrees, check the entire starting
node of each subtree against the corresponding computed successor. -/
theorem join_safe (s : Node) {a b : Node} (l : Safe a) (r : Safe b)
    (ok : s.h ≤ 4096 ∧ child s 0 = a ∧ child s 1 = b) : Safe s :=
  fork_safe s ok.1 (ok.2.1.symm ▸ l) (ok.2.2.symm ▸ r)

inductive Tree where
  | stop (cuts : List Nat)
  | fork (left right : Tree)

def verify (s : Node) : Tree → Bool
  | .stop cuts => (decide (s.h ≤ 4096) && s.f == 0) || reject s.rev.reverse cuts
  | .fork a b => decide (s.h ≤ 4096) && verify (child s 0) a && verify (child s 1) b

abbrev FilterOK := ∀ {w : List Tag}, LiftDepth 12 w → w.foldl step12 0 ≠ 15

theorem sound (filter : FilterOK) (s : Node) (tree : Tree)
    (ok : verify s tree = true) : Safe s := by
  induction tree generalizing s with
  | fork a b ia ib =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact fork_safe s ok.1.1 (ia _ ok.1.2) (ib _ ok.2)
  | stop cuts =>
    intro u walk valid paint
    simp only [verify, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    rcases ok with ⟨below, expired⟩ | bad
    · cases u with
      | nil => exact Nat.not_lt_of_ge below walk
      | cons t ts => exact (Nat.ne_of_gt walk.2.2.1) expired
    · have sub : s.rev.reverse <:+: s.rev.reverse ++ u := ⟨[],u,rfl⟩
      exact reject_sound filter bad (valid.segment sub) (paint.segment sub (Nat.le_refl _))

end SmallMachine1494Symbolic.Eleven
