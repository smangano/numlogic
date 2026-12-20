import SmallMachine17169DFA

/-! The final nine states describe the possible unread suffixes of
the seven values remaining after eleven two-tick comparisons. -/

namespace SmallMachine17169
open SmallMachineSlow

def lastReader : DFA := ⟨[
  (1,2,true), (3,2,true), (4,5,false), (6,2,true), (4,4,false),
  (7,8,false), (6,4,true), (4,8,false), (4,6,false)]⟩

private def suffixes (q : Nat) : List Nat :=
  let sets := [[0,15,27,30,54,60,108], [0,15,27,30,54], [7,13], [0,15,27],
    [], [3,6], [0], [3], [1]]
  sets[q]?.getD []

/-- At an accepting state the empty suffix has value zero. Restore one
low bit at a time to lift membership back to the starting state. -/
private theorem suffix_sound (d : DFA) (s : Nat → List Nat)
    (valid : ∀ q ∈ List.range d.rows.length, (d.ok q = true → 0 ∈ s q) ∧
      ∀ b ∈ [0,1], d.go q b ∈ List.range d.rows.length ∧
        ∀ n ∈ s (d.go q b), b + 2*n ∈ s q)
    (y q : Nat) (hq : q ∈ List.range d.rows.length) (h : d.read q y = true) :
    y ∈ s q := by
  induction y using Nat.strongRecOn generalizing q with
  | ind y ih =>
    by_cases hz : y = 0
    · subst y
      rw [d.read_zero] at h
      exact (valid q hq).1 h
    rw [d.read_step q y (by omega)] at h
    obtain ⟨next, restore⟩ := (valid q hq).2 (y%2) (by simp; omega)
    have mem := restore (y/2) (ih (y/2) (by omega) _ next h)
    rwa [Nat.mod_add_div] at mem

theorem last_sound (y : Nat) (h : lastReader.read 0 y = true) :
    y ∈ [0,15,27,30,54,60,108] :=
  suffix_sound lastReader suffixes (by decide +kernel) y 0 (by decide) h

/-- Every listed value occurs at tick two and retains its score at
each of the next eleven even ticks. -/
theorem last_realized (y : Nat) (hy : y ∈ [0,15,27,30,54,60,108]) :
    ∃ x, run 17169 x 2 = y ∧
      ∀ i ∈ List.range 12, score (run 17169 x (2 + 2*i)) = score y := by
  have check : ∀ z ∈ [0,15,27,30,54,60,108], ∃ x ∈ [0,4,12,5,21,16,48],
      run 17169 x 2 = z ∧
      ∀ i ∈ List.range 12, score (run 17169 x (2 + 2*i)) = score z := by
    decide +kernel
  obtain ⟨x, _, h⟩ := check y hy
  exact ⟨x, h⟩

end SmallMachine17169
