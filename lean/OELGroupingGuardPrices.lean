import OELGroupingExclusions

/-!
# Exact prices for the first two 1494 growth bounds

These certificates concern the move language in §6 of `notes/1494-speed.md`.
A separate proof must show which orbit segments have this alphabet and
avoid these words.
-/

namespace Guarded1494
open OELGrouping.Exclusions OELGrouping.Cycles

def moves : Word := [1,-2]
def fourG : Word := [1,1,1,1]
def recordOne : Word := (List.replicate 10 [-2,1,1,1]).flatten

/-- A leading run of gains costs three per letter at scale four. -/
def quarterPrice (v : Vertex [fourG]) : Int := 3 * v.val.length

theorem quarter : Checked moves [fourG] 1 4 9 quarterPrice := by decide +kernel

/-- Each nonempty context is a proper suffix of record 1. At scale 13 a G
costs 10 and an S refunds 29, so a block of SGGG costs exactly one. -/
def improvedPrice (v : Vertex [fourG,recordOne]) : Int :=
  ↑(v.val.length / 4) + 10 * ↑(v.val.length % 4)

theorem improved : Checked moves [fourG,recordOne] 3 13 39 improvedPrice := by
  decide +kernel

/-! The lower bounds below only witness paths in the word graph.
They do not assert that a single orbit of 1494 follows those paths. -/

private def legal (F : List Word) : Word → Bool
  | [] => true
  | i :: w => decide (i ∈ moves ∧ Allowed F i w) && legal F w

private theorem path {w : Word} {F : List Word} (a b : Int)
    (ok : legal F w = true) :
    Walk (Edge moves F a b) (context F w) (context F []) (b * w.sum - a * w.length) := by
  induction w with
  | nil => simpa using Walk.nil (E := Edge moves F a b) (context F [])
  | cons i w ih =>
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hi, allow⟩, rest⟩ := ok
    have step : Edge moves F a b (context F (i :: w)) (b * i - a) (context F w) :=
      ⟨i, hi, (allowed_iff F i w).mpr allow, (context_step F i w).symm, rfl⟩
    have eq : b * (i :: w).sum - a * (↑(i :: w).length : Int) =
        b * i - a + (b * w.sum - a * w.length) := by
      simp only [List.sum_cons, List.length_cons, Int.natCast_succ, Int.mul_add, Int.mul_one]
      omega
    rw [eq]
    exact .cons step (ih rest)

private theorem allowance_min {w : Word} {F : List Word} {a b d : Int}
    {p : Vertex F → Int} (h : Checked moves F a b d p) (ok : legal F w = true) :
    b * w.sum - a * w.length ≤ d := by
  have := h.potential.bound (path a b ok)
  have := (h.2 (context F w) (List.mem_attach ..)).1
  omega

/-- With only GGGG excluded the loop SGGG remains. The three initial
gains impose the full transient even at the optimal slope. -/
theorem quarter_lower {a b d : Int} {p : Vertex [fourG] → Int}
    (h : Checked moves [fourG] a b d p) :
    b ≤ 4*a ∧ 3*b - 3*a ≤ d := by
  have loop := path (F := [fourG]) (w := [-2,1,1,1]) a b (by decide +kernel)
  rw [show context [fourG] [-2,1,1,1] = context [fourG] [] by decide +kernel] at loop
  have cycle := h.potential.noPositiveCycle loop
  have start := allowance_min (w := [1,1,1]) h (by decide +kernel)
  rw [show ([-2,1,1,1] : Word).sum = 1 by decide +kernel,
      show (([-2,1,1,1] : Word).length : Int) = 4 by decide +kernel] at cycle
  rw [show ([1,1,1] : Word).sum = 3 by decide +kernel,
      show (([1,1,1] : Word).length : Int) = 3 by decide +kernel] at start
  constructor <;> omega

/-- SGG followed by nine copies of SGGG closes a cycle of gain 9 in 39
ticks. Starting with GGG instead gives a legal path of gain 12 in 39
ticks, attaining the allowance at slope 3/13. -/
theorem improved_lower {a b d : Int} {p : Vertex [fourG,recordOne] → Int}
    (h : Checked moves [fourG,recordOne] a b d p) :
    3*b ≤ 13*a ∧ 12*b - 39*a ≤ d := by
  let cycleWord : Word := [-2,1,1] ++ recordOne.drop 4
  let startWord : Word := recordOne.drop 1
  have loop := path (F := [fourG,recordOne]) (w := cycleWord) a b (by decide +kernel)
  rw [show context [fourG,recordOne] cycleWord = context [fourG,recordOne] []
      by decide +kernel] at loop
  have cycle := h.potential.noPositiveCycle loop
  have start := allowance_min (w := startWord) h (by decide +kernel)
  rw [show cycleWord.sum = 9 by decide +kernel,
      show (cycleWord.length : Int) = 39 by decide +kernel] at cycle
  rw [show startWord.sum = 12 by decide +kernel,
      show (startWord.length : Int) = 39 by decide +kernel] at start
  constructor <;> omega

end Guarded1494
