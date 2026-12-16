import SmallMachineRankCore
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Rank

/-!
# Ordinal height of regular rankings

The height here is the supremum of successors of the point ranks over
positive integers. We use Mathlib's well-founded rank on the entire
relation, so incomparable words need not have distinct point ranks.
-/

namespace SmallMachineRank
open Ordinal

variable {R : Rel} (wf : WellFounded (Edge R))

/-- Mathlib rank, with the descending argument of R put first in Edge. -/
noncomputable def pointRank (x : ℕ) : Ordinal.{0} := (wf.apply x).rank

/-- Height of the order restricted to positive input words. -/
noncomputable def height : Ordinal.{0} :=
  ⨆ x : { x : ℕ // 0 < x }, Order.succ (pointRank wf x.val)

theorem pointRank_lt {y x : ℕ} (h : Edge R y x) :
    pointRank wf y < pointRank wf x :=
  (wf.apply x).rank_lt_of_rel h

theorem depth_le_rank {x n : ℕ} (hx : 0 < x) (h : Depth R n x) :
    (n : Ordinal) ≤ pointRank wf x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Depth] at h
    obtain ⟨y, hy, step, below⟩ := h
    rw [Nat.cast_succ, ← Order.succ_eq_add_one, Order.succ_le_iff]
    exact lt_of_le_of_lt (ih hy below) (pointRank_lt wf ⟨hx,hy,step⟩)

theorem above_le_rank {x n : ℕ} (hx : 0 < x) (h : Above R n x) :
    ω + n ≤ pointRank wf x := by
  induction n generalizing x with
  | zero =>
    rw [Above] at h
    rw [Nat.cast_zero, add_zero, omega0_le]
    exact fun m => depth_le_rank wf hx (h m)
  | succ n ih =>
    rw [Above] at h
    obtain ⟨y, hy, step, below⟩ := h
    rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one, Order.succ_le_iff]
    exact lt_of_le_of_lt (ih hy below) (pointRank_lt wf ⟨hx,hy,step⟩)

/-- The witnesses provided by Lower are cofinal in the second copy of ω. -/
theorem height_lower (h : Lower R) : ω + ω ≤ height wf := by
  rw [← Ordinal.iSup_add_natCast ω]
  apply Ordinal.iSup_le
  intro n
  obtain ⟨x,hx,above⟩ := h n
  exact le_trans (above_le_rank wf hx above) <|
    le_trans (Order.le_succ _) <| Ordinal.le_iSup
      (fun z : { z : ℕ // 0 < z } => Order.succ (pointRank wf z.val)) ⟨x,hx⟩

/-- Any ordinal labelling decreasing on every pair dominates the actual rank. -/
theorem pointRank_le (f : ℕ → Ordinal.{0})
    (decrease : ∀ x y, Edge R y x → f y < f x) (x : ℕ) :
    pointRank wf x ≤ f x := by
  induction x using wf.induction with
  | h x ih =>
    rw [pointRank, Acc.rank_eq]
    apply Ordinal.iSup_le
    intro y
    apply Order.succ_le_iff.mpr
    exact lt_of_le_of_lt (ih y.val y.property) (decrease x y.val y.property)

/-- Realize the two ordered blocks as i and ω+i. No surjectivity is needed. -/
theorem height_upper (h : TwoBlocks R) : height wf ≤ ω + ω := by
  obtain ⟨block,index,eq⟩ := h
  let f (x : ℕ) : Ordinal.{0} := if block x then ω + index x else index x
  have decr (x y : ℕ) (e : Edge R y x) : f y < f x := by
    rcases (eq x y e.1 e.2.1).mp e.2.2 with ⟨hi,lo⟩ | ⟨same,lt⟩
    · simp only [f,hi,lo,Bool.false_eq_true,if_true,if_false]
      exact lt_of_lt_of_le (natCast_lt_omega0 _) (le_add_right le_rfl)
    simp only [f,same]
    split
    · exact add_lt_add_right (Nat.cast_lt.mpr lt) _
    · exact Nat.cast_lt.mpr lt
  apply Ordinal.iSup_le
  intro x
  apply Order.succ_le_iff.mpr
  refine lt_of_le_of_lt (pointRank_le wf f decr _) ?_
  unfold f
  split
  · exact add_lt_add_right (natCast_lt_omega0 _) _
  · exact lt_of_lt_of_le (natCast_lt_omega0 _) (le_add_right le_rfl)

theorem height_exact (lower : Lower R) (upper : TwoBlocks R) :
    height wf = ω + ω :=
  le_antisymm (height_upper wf upper) (height_lower wf lower)

end SmallMachineRank
