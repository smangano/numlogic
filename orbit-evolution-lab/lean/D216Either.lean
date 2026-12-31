import SmallMachineBound

/-! Negative control for scoring. This is deliberately outside the task bank.
The disjunction alone is a corollary of NoRepeat.escapes on every valid table. -/
open SmallMachineSlow SmallMachineBound

theorem D216.either (c : Nat) (hf : Flushes c) :
    Cycles c ∨ ∃ x, Escapes c x := by
  by_cases h : Cycles c
  · exact Or.inl h
  right
  apply Classical.byContradiction
  intro no
  apply h
  refine ⟨hf, fun x => ?_⟩
  apply Classical.byContradiction
  intro hr
  have nr : NoRepeat c x := fun i j hij e => hr ⟨i, j, hij, e⟩
  exact no ⟨x, nr.escapes⟩
