import SmallMachine1494SymbolicRestart
import SmallMachine1494SymbolicDeepCheck

/-!
# Checking impossible continuations of a bounded-gap walk

Only the row, next record threshold, remaining ticks and current filter
state are needed here. Each checked entry rules out both next choices.
The table can have cycles because the proof inducts on the remaining
word. A return to zero is a reason to stop only for a positive walk.
-/

namespace SmallMachine1494Symbolic.Blind
open SmallMachineSlow SmallMachine1494Free SmallMachine1494Lift

/-- Keep the same depth, deadline and palette throughout a checked tree.
Only a one-sided filter is needed. Its transfer theorem is supplied
separately, so parts of the tree can be checked in parallel. -/
structure Config where
  depth : Nat
  gap : Nat
  colors : Nat
  step : Deep.Step
  dead : Nat
  absorbing : ∀ a, step dead a = dead

abbrev Config.goal (cfg : Config) := 2^cfg.depth

structure State where
  x : Nat
  h : Nat
  f : Nat
  q : Nat
  deriving DecidableEq

def child (cfg : Config) (s : State) (b : Bit) : State :=
  let y := g (state b) s.x
  ⟨y, if s.h ≤ y then 2*s.h else s.h, if s.h ≤ y then cfg.gap else s.f-1,
    cfg.step s.q (tag (low s.x) b)⟩

structure Table (cfg : Config) where
  size : Nat
  entry : Nat → State × Nat × Nat

variable {cfg : Config}

/-- A failed lift can reject even a completed word. The other three
reasons to stop are valid only before crossing the final threshold. -/
def stops (t : Table cfg) (s : State) (i : Nat) : Bool :=
  s.q == cfg.dead || (decide (s.h ≤ cfg.goal) &&
    (s.x == 0 || s.f == 0 || (decide (i < t.size) && (t.entry i).1 == s)))

def test (t : Table cfg) (i : Nat) : Bool :=
  let r := t.entry i
  decide (r.1.h ≤ cfg.goal) && stops t (child cfg r.1 0) r.2.1 && stops t (child cfg r.1 1) r.2.2

private theorem stays_dead (cfg : Config) (u : List Tag) : u.foldl cfg.step cfg.dead = cfg.dead := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.foldl_cons, cfg.absorbing]
    exact ih

theorem stops_sound {t : Table cfg} (ok : Deep.RangeChecked (test t) 0 t.size)
    {s : State} {i : Nat} (stop : stops t s i = true) {u : List Tag}
    (walk : Walk cfg.gap cfg.goal s.x s.h s.f u) (pos : StaysPositive s.x u)
    (live : u.foldl cfg.step s.q ≠ cfg.dead) : False := by
  induction u generalizing s i with
  | nil =>
    rw [stops, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at stop
    rcases stop with dead | h
    · exact live (eq_of_beq dead)
    · exact Nat.not_lt_of_ge h.1 walk
  | cons a u ih =>
    rw [Walk] at walk
    rw [StaysPositive] at pos
    simp only [stops, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at stop
    rcases stop with dead | ⟨_, (zero | expired) | ⟨bound, same⟩⟩
    · exact live (dead.symm ▸ stays_dead cfg (a :: u))
    · exact Nat.ne_of_gt pos.1 zero
    · exact Nat.ne_of_gt walk.2.2.1 expired
    · have checked := ok i (Nat.zero_le i) bound
      simp only [test, Bool.and_eq_true, same] at checked
      have next : ∃ j, stops t (child cfg s (choice a)) j = true := by
        rcases (show ∀ b : Bit, b = 0 ∨ b = 1 by decide) (choice a) with h | h
        · rw [h]; exact ⟨_, checked.1.2⟩
        · rw [h]; exact ⟨_, checked.2⟩
      obtain ⟨_, h⟩ := next
      refine ih h walk.2.2.2 pos.2 ?_
      have label := (show ∀ (b : Bit) (t : Tag), b = parity t → tag b (choice t) = t
        by decide) _ a walk.1
      simpa only [child, label, List.foldl_cons] using live

end SmallMachine1494Symbolic.Blind
