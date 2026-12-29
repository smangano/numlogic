import SixthWords
import OELGroupingGuarded

/-!
# Sharpness of the full 1494 word graph

The cycle Q from §6 of notes/1494-speed.md gains three in eighteen
ticks. Eight further copies outlast every stored context, so prepending
one legal copy gives a closed walk. The conclusion concerns only the
abstract graph, without any claim of an orbit realizing this repetition.
-/

namespace Sixth1494
open OELGrouping.Exclusions OELGrouping.Cycles

private theorem proper_short {s w : Word} (h : s ∈ proper w) : s.length < w.length := by
  induction w with
  | nil => contradiction
  | cons i w ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ih ht)

/-- The context depends only on the first letters, up to the maximum
forbidden word length. There is no need to compute the context itself. -/
private theorem same_context {F : List Word} {x y : Word} (hxy : x <+: y)
    (long : ∀ w ∈ F, w.length ≤ x.length) : context F x = context F y := by
  have eq : candidates F x = candidates F y := by
    apply List.filter_congr
    intro s hs
    have len : s.length ≤ x.length := by
      simp only [states, List.mem_eraseDups, List.mem_cons, List.mem_flatMap] at hs
      rcases hs with rfl | ⟨w, hw, ht⟩
      · exact Nat.zero_le _
      · exact Nat.le_trans (Nat.le_of_lt (proper_short ht)) (long w hw)
    have iff : s <+: x ↔ s <+: y := ⟨fun h => h.trans hxy,
      fun h => List.prefix_of_prefix_length_le h hxy len⟩
    simp only [iff]
  apply Subtype.ext
  simp only [context, eq]

private def legal (A : Word) (F : List Word) (pad : Word) : Word → Bool
  | [] => true
  | i :: w => decide (i ∈ A ∧ Allowed F i (w ++ pad)) && legal A F pad w

private theorem path {A : Word} {F : List Word} {pad w : Word} (a b : Int)
    (ok : legal A F pad w = true) :
    Walk (Edge A F a b) (context F (w ++ pad)) (context F pad)
      (b * w.sum - a * w.length) := by
  induction w with
  | nil => simpa using Walk.nil (E := Edge A F a b) (context F pad)
  | cons i w ih =>
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hi, allow⟩, rest⟩ := ok
    have step : Edge A F a b (context F (i :: (w ++ pad))) (b * i - a)
        (context F (w ++ pad)) :=
      ⟨i, hi, (allowed_iff F i _).mpr allow, (context_step F i _).symm, rfl⟩
    have eq : b * (i :: w).sum - a * (↑(i :: w).length : Int) =
        b * i - a + (b * w.sum - a * w.length) := by
      simp only [List.sum_cons, List.length_cons, Int.natCast_succ, Int.mul_add, Int.mul_one]
      omega
    rw [eq]
    exact .cons step (ih rest)

private def period : Word := [-2,1,1, -2,1,1, -2,1,1,1, -2,1,1,1, -2,1,1,1]
private def pad := (List.replicate 8 period).flatten

theorem lower {a b d : Int} {p : Vertex forbidden → Int}
    (h : Checked moves forbidden a b d p) : b ≤ 6*a := by
  have ok : legal moves forbidden pad period = true := by decide +kernel
  have eq : context forbidden pad = context forbidden (period ++ pad) :=
    same_context (by decide +kernel) (by decide +kernel)
  have loop := path a b ok
  rw [← eq] at loop
  have cycle := h.potential.noPositiveCycle loop
  rw [show period.sum = 3 by decide +kernel,
      show (period.length : Int) = 18 by decide +kernel] at cycle
  omega

/-- A finite path pays the full 41 units of scaled allowance. The
numbers specify the counts of gains after successive losses. -/
private def transient : Word :=
  [1,1,1] ++ ([3,3,3,3,3,3,3,3,3, 2,2, 3,3,3, 2,2, 3,3, 2,2, 3,3,3,3,3,3,3,3] : List Nat).flatMap
    (fun n => -2 :: List.replicate n 1)

theorem allowance_lower {d : Int} {p : Vertex forbidden → Int}
    (h : Checked moves forbidden 1 6 d p) : 41 ≤ d := by
  have ok : legal moves forbidden [] transient = true := by decide +kernel
  have cost := h.potential.bound (path 1 6 ok)
  have cap := (h.2 (context forbidden (transient ++ [])) (List.mem_attach ..)).1
  rw [show transient.sum = 25 by decide +kernel,
      show (transient.length : Int) = 109 by decide +kernel] at cost
  omega

#print axioms lower
#print axioms allowance_lower
end Sixth1494
