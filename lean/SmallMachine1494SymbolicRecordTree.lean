import SmallMachine1494SymbolicBlind
import SmallMachine1494SymbolicClique

/-!
# A record tree with certified shortcuts

Check a positive record walk, retaining its full prefix for the cut
tests. A branch that cannot reach the goal even without the coloring
conditions can instead stop at a verified entry of the smaller table.
The extra condition on each factor is a parameter. The earlier trees
use ordinary deterministic splice colors. The seventeen-state tree
also requires all powers between two equally colored cuts to lift.
-/

namespace SmallMachine1494Symbolic.RecordTree
open SmallMachineSlow SmallMachine1494Free SmallMachine1494Lift

structure Node where
  rev : List Tag
  s : Blind.State
  deriving DecidableEq

variable (cfg : Blind.Config)

def child (v : Node) (b : Bit) : Node :=
  ⟨tag (low v.s.x) b :: v.rev, Blind.child cfg v.s b⟩

variable (criterion : List Tag → Prop)

def Safe (v : Node) : Prop :=
  ∀ u, Walk cfg.gap cfg.goal v.s.x v.s.h v.s.f u → StaysPositive v.s.x u →
    u.foldl cfg.step v.s.q ≠ cfg.dead → LiftDepth cfg.depth (v.rev.reverse ++ u) →
    WordColorable (v.rev.reverse ++ u) cfg.depth cfg.colors →
    (∀ w, w <:+: v.rev.reverse ++ u → criterion w) → False

variable {cfg criterion}

theorem fork_safe (v : Node) (below : v.s.h ≤ cfg.goal)
    (left : Safe cfg criterion (child cfg v 0)) (right : Safe cfg criterion (child cfg v 1)) : Safe cfg criterion v := by
  intro u walk pos live valid paint det
  cases u with
  | nil => exact Nat.not_lt_of_ge below walk
  | cons a u =>
    have branch (b : Bit) : Safe cfg criterion (child cfg v b) := by
      rcases (show ∀ a : Bit, a = 0 ∨ a = 1 by decide) b with rfl | rfl
      · exact left
      · exact right
    rw [Walk] at walk
    rw [StaysPositive] at pos
    have label := (show ∀ (b : Bit) (t : Tag), b = parity t → tag b (choice t) = t
      by decide) _ a walk.1
    have eq : (child cfg v (choice a)).rev.reverse ++ u = v.rev.reverse ++ a :: u := by
      simp [child, label]
    refine branch (choice a) u walk.2.2.2 pos.2 ?_ (eq.symm ▸ valid)
      (eq.symm ▸ paint) (eq.symm ▸ det)
    simpa only [child, Blind.child, label, List.foldl_cons] using live

theorem join_safe (v : Node) {a b : Node} (l : Safe cfg criterion a) (r : Safe cfg criterion b)
    (ok : v.s.h ≤ cfg.goal ∧ child cfg v 0 = a ∧ child cfg v 1 = b) : Safe cfg criterion v :=
  fork_safe v ok.1 (ok.2.1.symm ▸ l) (ok.2.2.symm ▸ r)

inductive Tree where
  | stop (index : Nat)
  | clique (cuts : List Nat)
  | factor
  | fork (left right : Tree)

variable (cfg criterion)

abbrev FilterOK := ∀ {w : List Tag}, LiftDepth cfg.depth w → w.foldl cfg.step 0 ≠ cfg.dead

def Excluded (ws : List (List Tag)) := ∀ w ∈ ws, ¬ criterion w

variable {cfg criterion}

theorem Excluded.cons {w : List Tag} {ws : List (List Tag)}
    (h : ¬ criterion w) (rest : Excluded criterion ws) : Excluded criterion (w :: ws) := by
  intro v mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact h
  · exact rest v m

theorem Excluded.nil : Excluded criterion [] := by simp [Excluded]

def Checks (t : Blind.Table cfg) (ws : List (List Tag)) : Prop :=
  FilterOK cfg ∧ Deep.RangeChecked (Blind.test t) 0 t.size ∧ Excluded criterion ws

variable (t : Blind.Table cfg) (ws : List (List Tag))

def verify (v : Node) : Tree → Bool
  | .stop i => Blind.stops t v.s i
  | .clique cuts => Crossing.reject cfg.step cfg.dead cfg.colors v.rev.reverse cuts
  | .factor => ws.any (fun w => w.isSuffixOf v.rev.reverse)
  | .fork l r => decide (v.s.h ≤ cfg.goal) && verify (child cfg v 0) l && verify (child cfg v 1) r

theorem sound (checks : Checks (criterion := criterion) t ws) (v : Node) (tree : Tree)
    (ok : verify t ws v tree = true) : Safe cfg criterion v := by
  induction tree generalizing v with
  | fork l r il ir =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact fork_safe v ok.1.1 (il _ ok.1.2) (ir _ ok.2)
  | stop i =>
    intro u walk pos live _ _ _
    exact Blind.stops_sound checks.2.1 (s := v.s) (i := i) ok walk pos live
  | clique cuts =>
    intro u _ _ _ lift paint _
    have sub : v.rev.reverse <:+: v.rev.reverse ++ u := ⟨[],u,rfl⟩
    exact Crossing.reject_sound (cuts := cuts) checks.1 ok (lift.segment sub)
      (paint.segment sub (Nat.le_refl _))
  | factor =>
    intro u _ _ _ _ _ det
    rw [verify, List.any_eq_true] at ok
    obtain ⟨w,mem,suf⟩ := ok
    have sub : v.rev.reverse <:+: v.rev.reverse ++ u := ⟨[],u,rfl⟩
    exact checks.2.2 w mem
      (det w ((List.isSuffixOf_iff_suffix.mp suf).isInfix.trans sub))

end SmallMachine1494Symbolic.RecordTree
