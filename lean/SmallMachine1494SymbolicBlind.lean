import SmallMachine1494SymbolicRestart
import SmallMachine1494SymbolicFilter15Table
import SmallMachine1494SymbolicDeepCheck

/-!
# Checking impossible continuations of the depth-fifteen walk

Only the row, next record threshold, remaining ticks and current filter
state are needed here. Each checked entry rules out both next choices.
The table can have cycles because the proof inducts on the remaining
word. A return to zero is a reason to stop only for a positive walk.
-/

namespace SmallMachine1494Symbolic.Blind
open SmallMachineSlow SmallMachine1494Free SmallMachine1494Lift

structure State where
  x : Nat
  h : Nat
  f : Nat
  q : Nat
  deriving DecidableEq

def child (s : State) (b : Bit) : State :=
  let y := g (state b) s.x
  ⟨y, if s.h ≤ y then 2*s.h else s.h, if s.h ≤ y then 19 else s.f-1,
    step15 s.q (tag (low s.x) b)⟩

structure Table where
  size : Nat
  entry : Nat → State × Nat × Nat

/-- A failed lift can reject even a completed word. The other three
reasons to stop are valid only before crossing the final threshold. -/
def stops (t : Table) (s : State) (i : Nat) : Bool :=
  s.q == 18 || (decide (s.h ≤ 32768) &&
    (s.x == 0 || s.f == 0 || (decide (i < t.size) && (t.entry i).1 == s)))

def test (t : Table) (i : Nat) : Bool :=
  let r := t.entry i
  decide (r.1.h ≤ 32768) && stops t (child r.1 0) r.2.1 && stops t (child r.1 1) r.2.2

private theorem stays_dead (u : List Tag) : u.foldl step15 18 = 18 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.foldl_cons, show ∀ a, step15 18 a = 18 by decide +kernel]
    exact ih

theorem stops_sound {t : Table} (ok : Deep.RangeChecked (test t) 0 t.size)
    {s : State} {i : Nat} (stop : stops t s i = true) {u : List Tag}
    (walk : Walk 19 32768 s.x s.h s.f u) (pos : StaysPositive s.x u)
    (live : u.foldl step15 s.q ≠ 18) : False := by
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
    · exact live (dead.symm ▸ stays_dead (a :: u))
    · exact Nat.ne_of_gt pos.1 zero
    · exact Nat.ne_of_gt walk.2.2.1 expired
    · have checked := ok i (Nat.zero_le i) bound
      simp only [test, Bool.and_eq_true, same] at checked
      have next : ∃ j, stops t (child s (choice a)) j = true := by
        rcases (show ∀ b : Bit, b = 0 ∨ b = 1 by decide) (choice a) with h | h
        · rw [h]; exact ⟨_, checked.1.2⟩
        · rw [h]; exact ⟨_, checked.2⟩
      obtain ⟨_, h⟩ := next
      refine ih h walk.2.2.2 pos.2 ?_
      have label := (show ∀ (b : Bit) (t : Tag), b = parity t → tag b (choice t) = t
        by decide) _ a walk.1
      simpa only [child, label, List.foldl_cons] using live

end SmallMachine1494Symbolic.Blind
