import SmallMachine1494SymbolicExtinct
import SmallMachine1494SymbolicNine

/-!
# Consequences of the nine-tick extinction check

Claude's record test (board, 27 December 2026, 16:47 UTC) applies to
symbolic certificates via the total-padding argument. It only rules out
the specified budgets. It does not assert that longer waits also fail.
-/

namespace SmallMachine1494Symbolic

theorem Record.earlier {D n k y : Nat} (p : Record D k y) (le : n ≤ k) :
    ∃ x, Record D n x := by
  induction p with
  | base =>
    have : n = 0 := by omega
    subst n
    exact ⟨1, .base⟩
  | @next k x y prev gap ih =>
    by_cases h : n ≤ k
    · exact ih h
    have : n = k+1 := by omega
    subst n
    exact ⟨_, .next prev gap⟩

theorem Record.needs_ten {D k y : Nat} (p : Record D k y) (le : 44 ≤ k) :
    10 ≤ D := by
  obtain ⟨x, q⟩ := p.earlier le
  apply Classical.byContradiction
  intro lt
  exact extinct9 x (q.mono (by omega))

/-- All three budgets have exactly the same last attainable level. -/
theorem last_level {k D : Nat} (lo : 7 ≤ D) (hi : D ≤ 9) :
    (∃ x, Record D k x) ↔ k ≤ 43 := by
  constructor
  · rintro ⟨x,p⟩
    apply Classical.byContradiction
    intro h
    have := p.needs_ten (by omega)
    omega
  · intro h
    exact (record43_seven.mono lo).earlier h

/-- The minimum possible largest gap on a chain is exactly ten
throughout this interval. The upper bound uses one chain and the lower
bound applies to all chains. -/
theorem record_threshold {k D : Nat} (lo : 44 ≤ k) (hi : k ≤ 114) :
    (∃ x, Record D k x) ↔ 10 ≤ D := by
  constructor
  · rintro ⟨x,p⟩
    exact p.needs_ten lo
  · intro h
    exact (record114.mono h).earlier hi

/-- This applies even when the recognizer accepts fictitious words. -/
theorem Recognizer.at_least_seven {m : Nat} (A : Recognizer m)
    (c : Certificate A.accepts) : 7 ≤ m := by
  have := A.from_extinction extinct9 c
  omega

end SmallMachine1494Symbolic
