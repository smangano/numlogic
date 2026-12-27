import SmallMachine1494SymbolicWalk
import SmallMachine1494SymbolicDetTransfer

/-!
# Removing returns to zero from the record search

After a return the outstanding threshold may be much larger than one.
Inserting the smaller thresholds only gives the walk extra resets of
its clock. A tick cannot skip across two consecutive powers of two,
so the original deadlines are respected. Keep the last departure and
all subsequent labels as a factor of the original word.
-/

namespace SmallMachine1494Symbolic
open SmallMachineSlow SmallMachine1494Free SmallMachine1494Lift

/-- Test the row before each remaining tick. -/
def StaysPositive (x : Nat) : List Tag → Prop
  | [] => True
  | t :: ts => 0 < x ∧ StaysPositive (g (state (choice t)) x) ts

variable {D goal x f : Nat} {u : List Tag}

private theorem below_next (t : Tag) {b : Nat} (small : x < 2^b) :
    g (state (choice t)) x < 2^(b+1) := by
  have step := (admissible (state (choice t)) x).project b
  rw [Nat.div_eq_of_lt small] at step
  rw [Nat.pow_succ', ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  rcases step with eq | eq <;> rw [eq] <;> decide +kernel

/-- A lower intermediate threshold cannot delay a reset. When
the old goal has already been reached, keep the same threshold. -/
private theorem Walk.lower {a b f' : Nat} (walk : Walk D goal x (2^a) f u)
    (le : b ≤ a) (small : x < 2^b) (active : b < a → 2^a ≤ goal)
    (fuel : f ≤ D) (more : f ≤ f') : Walk D goal x (2^b) f' u := by
  induction u generalizing a b x f f' with
  | nil =>
    rw [Walk] at walk ⊢
    have : b = a := by omega
    rwa [this]
  | cons t ts ih =>
    rw [Walk] at walk ⊢
    obtain ⟨label, needed, time, rest⟩ := walk
    have ordered := Nat.pow_le_pow_right (by decide : 0 < 2) le
    refine ⟨label, Nat.le_trans ordered needed, by omega, ?_⟩
    by_cases hit : 2^b ≤ g (state (choice t)) x
    · rw [if_pos hit, if_pos hit, ← Nat.pow_succ']
      by_cases same : b = a
      · subst b
        rwa [if_pos hit, if_pos hit, ← Nat.pow_succ'] at rest
      · have lt : b+1 ≤ a := by omega
        have next := below_next t small
        have below := Nat.lt_of_lt_of_le next (Nat.pow_le_pow_right (by decide : 0 < 2) lt)
        rw [if_neg (Nat.not_le.mpr below), if_neg (Nat.not_le.mpr below)] at rest
        exact ih rest lt next (fun _ => needed) (by omega) (by omega)
    · have miss := Nat.lt_of_lt_of_le (Nat.lt_of_not_ge hit) ordered
      rw [if_neg hit, if_neg hit]
      rw [if_neg (Nat.not_le.mpr miss), if_neg (Nat.not_le.mpr miss)] at rest
      exact ih rest le (Nat.lt_of_not_ge hit) active (by omega) (by omega)

private theorem Walk.positive_or_restart {a : Nat} (walk : Walk D goal x (2^a) f u)
    (fuel : f ≤ D) :
    StaysPositive x u ∨ ∃ v : List Tag, (1 :: v) <:+: u ∧
      Walk D goal 1 2 D v ∧ StaysPositive 1 v := by
  induction u generalizing x a f with
  | nil => exact .inl trivial
  | cons t ts ih =>
    have tail (v : List Tag) (sub : (1 :: v) <:+: ts) := List.infix_cons (a := t) sub
    by_cases zero : x = 0
    · subst x
      have needed : 2^a ≤ goal := by rw [Walk] at walk; exact walk.2.1
      have start := walk.lower (Nat.zero_le _) (by decide) (fun _ => needed) fuel fuel
      rw [Walk] at start
      have cases₀ : ∀ z : Tag, low 0 = parity z → z = 0 ∨ z = 1 := by decide +kernel
      rcases cases₀ t start.1 with rfl | rfl
      · have next := start.2.2.2
        rw [show g (state (choice 0)) 0 = 0 by decide +kernel,
          if_neg (by decide), if_neg (by decide)] at next
        rcases ih next (by omega) with pos | ⟨v, sub, ok⟩
        · cases ts with
          | nil => exact False.elim (Nat.not_lt_of_ge start.2.1 next)
          | cons => exact False.elim (Nat.lt_irrefl 0 pos.1)
        · exact .inr ⟨v, List.infix_cons sub, ok⟩
      · have next := start.2.2.2
        rw [show g (state (choice 1)) 0 = 1 by decide +kernel,
          if_pos (by decide), if_pos (by decide), ← Nat.pow_succ'] at next
        rcases ih next (Nat.le_refl _) with pos | ⟨v, sub, ok⟩
        · exact .inr ⟨ts, List.infix_refl _, next, pos⟩
        · exact .inr ⟨v, List.infix_cons sub, ok⟩
    · rw [Walk] at walk
      have rest := walk.2.2.2
      have follow (b g' : Nat) (next : Walk D goal (g (state (choice t)) x) (2^b) g' ts)
          (budget : g' ≤ D) : StaysPositive x (t :: ts) ∨ ∃ v : List Tag,
          (1 :: v) <:+: (t :: ts) ∧ Walk D goal 1 2 D v ∧ StaysPositive 1 v := by
        rcases ih next budget with pos | ⟨v, sub, ok⟩
        · exact .inl ⟨Nat.pos_of_ne_zero zero, pos⟩
        · exact .inr ⟨v, tail v sub, ok⟩
      by_cases hit : 2^a ≤ g (state (choice t)) x
      · rw [if_pos hit, if_pos hit, ← Nat.pow_succ'] at rest
        exact follow _ _ rest (Nat.le_refl _)
      · rw [if_neg hit, if_neg hit] at rest
        exact follow _ _ rest (by omega)

/-- Keep the last departure from zero. The same deadline works at
every level and the retained word inherits all factor-closed tests. -/
theorem restart (walk : Walk D goal 1 2 D u) :
    ∃ v : List Tag, (1 :: v) <:+: (1 :: u) ∧ Walk D goal 1 2 D v ∧ StaysPositive 1 v := by
  rcases Walk.positive_or_restart (a := 1) walk (Nat.le_refl _) with pos | ⟨v, sub, ok⟩
  · exact ⟨u, List.infix_refl _, walk, pos⟩
  · exact ⟨v, List.infix_cons sub, ok⟩

end SmallMachine1494Symbolic
