import SmallMachine1494SymbolicDeterminism

/-!
# Deterministic cut colors along a bounded-gap record path

A full certificate supplies one record word meeting all three tests.
Every factor inherits the deterministic coloring, so a failed test on
a prefix also rules out all its continuations.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

/-- Keep the colors from one occurrence of the factor. Its last cut
still participates in splices, but no outgoing rule there is needed. -/
theorem DeterministicColors.segment {d r k : Nat} {w a : List Tag}
    (h : DeterministicColors w k r) (sub : a <:+: w) (le : d ≤ k) :
    DeterministicColors a d r := by
  obtain ⟨p, s, rfl⟩ := sub
  rw [List.append_assoc] at h
  obtain ⟨c, rule, splice⟩ := h.suffix
  refine ⟨c, ?_, ?_⟩
  · intro i j hi hj same label
    apply rule i j (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) same
    rw [List.getElem_append_left hi, List.getElem_append_left hj]
    exact label
  · intro i j hi hj same
    have lift := splice i j (by rw [List.length_append]; omega)
      (by rw [List.length_append]; omega) same
    rw [List.take_append_of_le_length hi, List.drop_append_of_le_length hj,
      ← List.append_assoc] at lift
    exact (lift.of_le le).segment ⟨[], s, rfl⟩

/-- The normalized record word is a factor of an accepted word.
This single occurrence supplies a deterministic coloring, in addition
to the lift and arbitrary-cut tests used in the earlier bounds. -/
theorem Recognizer.spaced_deterministic {m : Nat} (A : Recognizer m)
    (c : Certificate A.accepts) {M : Nat} (small : m ≤ M) (pos : 2 ≤ M) (k : Nat) :
    ∃ u : List Tag, SmallMachine1494Symbolic.Walk (3*M/2 - 2) (2^k) 1 2 (3*M/2 - 2) u ∧
      LiftDepth k (1 :: u) ∧ WordColorable (1 :: u) k (M-1) ∧
      DeterministicColors (1 :: u) k (M-1) := by
  obtain ⟨b, w, _, mem, chain⟩ := A.chains c (A.spacing c small pos) k
  rw [Nat.sub_sub] at chain
  obtain ⟨u, rfl, walk⟩ := chain.walk
  have sub : (1 :: u) <:+: List.replicate b 0 ++ (1 :: u) :=
    ⟨List.replicate b 0, [], by simp⟩
  have factor : Factors A.accepts (1 :: u) := ⟨List.replicate b 0, [], by simpa⟩
  -- Use a positive test depth for the dead-state bound even if k = 0.
  have p := Recognizer.passes_of_certificate c (k+1)
  have colors := (p.word_colorable (by omega) mem).segment sub (Nat.le_succ k)
  have budget : m-1 ≤ M-1 := by omega
  exact ⟨u, walk, c.factor_depth factor k, colors.mono_colors budget,
    A.deterministic_colors c factor k budget⟩

end SmallMachine1494Symbolic
