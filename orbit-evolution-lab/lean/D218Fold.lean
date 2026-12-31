import Std

/-! Right fold of the canonical, low-first binary digits. No padding at zero.
    A function-valued accumulator allows the incoming state to travel up the word. -/
namespace D218

def fold {α : Type} (step : Nat → α → α) (start : α) (x : Nat) : α :=
  if x = 0 then start else step (x % 2) (fold step start (x / 2))
termination_by x
decreasing_by omega

theorem foldZero {α : Type} (step : Nat → α → α) (start : α) :
    fold step start 0 = start := by
  rw [fold, if_pos rfl]

theorem foldStep {α : Type} (step : Nat → α → α) (start : α)
    (x : Nat) (pos : 0 < x) :
    fold step start x = step (x % 2) (fold step start (x / 2)) := by
  rw [fold, if_neg (by omega)]

end D218
