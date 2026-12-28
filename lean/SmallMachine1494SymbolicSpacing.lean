import SmallMachine1494SymbolicEight
import SmallMachine1494SymbolicWalk
import SmallMachine1494SymbolicIndividual

/-!
# Spacing of zero carries for any state budget

A certificate with at most M states has at most M−1 live states.
Among the first ⌊3M/2⌋ cuts of projected padding we can select M with
carry zero. Two cuts then agree in both the state and the carry.
-/

namespace SmallMachine1494Symbolic.Recognizer
open SmallMachineSlow SmallMachine1494Lift

/-- Each pair of new cuts comes from a fresh triple. Even budgets
start with a triple at cut 0, odd budgets reserve cut 0 on its own. -/
private theorem select_zeros (bit : Nat → Bit) (d : Nat)
    (start : bit 0 = 0)
    (triple : ∀ i : Nat, i + 2 ≤ d →
      ∃ a b : Nat, i ≤ a ∧ a < b ∧ b ≤ i + 2 ∧ bit a = 0 ∧ bit b = 0)
    (M : Nat) (long : 3*M/2 ≤ d+1) :
    ∃ cut : Nat → Nat, (∀ i, i < M → cut i < 3*M/2 ∧ bit (cut i) = 0) ∧
      (∀ i j, i < j → j < M → cut i < cut j) := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    match M with
    | 0 => exact ⟨fun _ => 0, fun i hi => by omega, fun i j lt le => by omega⟩
    | 1 => exact ⟨fun _ => 0, fun _ _ => ⟨Nat.zero_lt_succ 0, start⟩, fun i j lt le => by omega⟩
    | n+2 =>
      obtain ⟨prev, valid, ord⟩ := ih n (by omega) (by omega)
      obtain ⟨a, b, ha, hab, hb, za, zb⟩ := triple (3*n/2) (by omega)
      let cut (i : Nat) := if i < n then prev i else if i = n then a else b
      refine ⟨cut, ?_, ?_⟩
      · intro i hi
        unfold cut
        split
        · rename_i h
          obtain ⟨bound, zero⟩ := valid i h
          exact ⟨by omega, zero⟩
        · split
          · exact ⟨by omega, za⟩
          · exact ⟨by omega, zb⟩
      · intro i j lt le
        by_cases hj : j < n
        · simp only [cut, if_pos hj, if_pos (show i < n by omega)]
          exact ord i j lt hj
        by_cases hi : i < n
        · have := (valid i hi).1
          simp only [cut, if_pos hi, if_neg hj]
          split <;> omega
        · have eq : i = n := by omega
          simpa [cut, eq, hj, show j ≠ n by omega] using hab

variable {m : Nat} (D : Recognizer m)

/-- At this many projected waits some pair of cuts can be spliced. -/
theorem spacing (c : Certificate D.accepts) {M : Nat} (small : m ≤ M) (pos : 2 ≤ M) :
    D.LoopsAt (3*M/2 - 1) := by
  intro v w d r hv start eq long
  let bit (i : Nat) := initial (v.drop i) r
  obtain ⟨cut, valid, ord⟩ := select_zeros bit d start (D.two_zeros c hv eq) M (by omega)
  obtain ⟨number, inj⟩ := D.live_budget c
  let vertex (i : Nat) : D.Vertex := ⟨D.run D.start (v.take i), ⟨_, rfl⟩,
    (D.prefix_iff _).mp ⟨v.drop i, by rwa [List.take_append_drop]⟩⟩
  let key (i : Nat) := (number (vertex (cut i))).val
  have bd (i : Nat) : key i < M - 1 := by unfold key; omega
  obtain ⟨i, j, lt, le, same⟩ := collision (M - 1) key bd
  have matchState : vertex (cut i) = vertex (cut j) := inj (Fin.ext same)
  obtain ⟨_, first⟩ := valid i (by omega)
  obtain ⟨bound, second⟩ := valid j (by omega)
  exact ⟨cut i, cut j, ord i j lt (by omega), by omega, congrArg Subtype.val matchState,
    first.trans second.symm⟩

/-- At each depth there is a record path with at most ⌊3M/2⌋−2 ticks
in every gap. For ten states this gives thirteen ticks. -/
theorem spaced_records (c : Certificate D.accepts) {M : Nat} (small : m ≤ M) (pos : 2 ≤ M)
    (k : Nat) : ∃ x, Record (3*M/2 - 2) k x := by
  simpa only [Nat.sub_sub] using D.records_of_loops c (D.spacing c small pos) k

/-- A single normalized word satisfies the record deadlines, the lift
test and the cut coloring constraint. These all hold for the same
factor even when the accepted word has leading padding. -/
theorem spaced_word (c : Certificate D.accepts) {M : Nat} (small : m ≤ M) (pos : 2 ≤ M)
    (k : Nat) (hk : 1 ≤ k) :
    ∃ u : List Tag, SmallMachine1494Symbolic.Walk (3*M/2 - 2) (2^k) 1 2 (3*M/2 - 2) u ∧
      (1 :: u).length ≤ 1 + k*(3*M/2 - 2) ∧ LiftDepth k (1 :: u) ∧
      WordColorable (1 :: u) k (M-1) := by
  obtain ⟨b, w, _, mem, chain⟩ := D.chains c (D.spacing c small pos) k
  rw [Nat.sub_sub] at chain
  obtain ⟨u, rfl, walk⟩ := chain.walk
  have p := passes_of_certificate c k
  have sub : (1 :: u) <:+: List.replicate b 0 ++ (1 :: u) :=
    ⟨List.replicate b 0, [], by simp⟩
  have factor : Factors D.accepts (1 :: u) := ⟨List.replicate b 0, [], by simpa⟩
  have colors := (p.word_colorable hk mem).segment sub (Nat.le_refl k)
  exact ⟨u, walk, chain.length_le, p.2 _ factor, colors.mono_colors (by omega)⟩

end SmallMachine1494Symbolic.Recognizer
