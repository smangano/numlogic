import SmallMachine1494SymbolicBound

/-!
# Coloring cuts by live states along their occurrences

For each required factor choose an occurrence in an accepted word.
The words and contexts may differ across cuts. Equal states permit
splicing the left context of one occurrence with the right context
of the other. Thus each forbidden directed crossing requires distinct
colors. The unused state after a forbidden word costs one extra state.
-/

namespace SmallMachine1494Symbolic.Recognizer
open SmallMachine1494Lift

/-- Choose one occurrence of each factor. Only a finite choice is needed. -/
private theorem contexts {n : Nat} {L : List Tag → Prop} (words : Fin n → List Tag)
    (occur : ∀ i, Factors L (words i)) :
    ∃ s t : Fin n → List Tag, ∀ i, L (s i ++ words i ++ t i) := by
  induction n with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨x, y, h⟩ := occur 0
    obtain ⟨s, t, rest⟩ := ih (fun i => words i.succ) (fun i => occur i.succ)
    refine ⟨Fin.cases x s, Fin.cases y t, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact h
    | succ i => exact rest i

/-- Removing a single state with no accepting continuation leaves a
coloring by at most m−1 colors. Each color permits every crossing among
its members, without assuming that all other pairs are incompatible. -/
theorem color_factors {m n : Nat} (A : Recognizer m) {dead : List Tag}
    (missing : ¬ Factors A.accepts dead) (u v : Fin n → List Tag)
    (occur : ∀ i, Factors A.accepts (u i ++ v i)) :
    ∃ color : Fin n → Fin (m-1), ∀ i j, color i = color j → Factors A.accepts (u i ++ v j) := by
  obtain ⟨s, t, selected⟩ := contexts (fun i => u i ++ v i) occur
  let q (i : Fin n) := A.run A.start (s i ++ u i)
  let unused := A.run A.start dead
  have right (i : Fin n) : A.final (A.run (q i) (v i ++ t i)) := by
    unfold q
    rw [← run_append]
    simpa only [accepts, List.append_assoc] using selected i
  have avoid (i : Fin n) : q i ≠ unused := by
    intro eq
    apply missing
    refine ⟨[], v i ++ t i, ?_⟩
    rw [List.nil_append, accepts, run_append, ← show q i = A.run A.start dead from eq]
    exact right i
  let color (i : Fin n) : Fin (m-1) :=
    ⟨if (q i).val < unused.val then (q i).val else (q i).val - 1, by
      have := avoid i
      split <;> omega⟩
  refine ⟨color, ?_⟩
  intro i j same
  have eq : q i = q j := by
    have e := congrArg Fin.val same
    have hi := avoid i
    have hj := avoid j
    simp only [color] at e
    split at e <;> split at e <;> omega
  refine ⟨s i, t j, ?_⟩
  rw [accepts, ← List.append_assoc (s i) (u i) (v j), List.append_assoc, run_append]
  change A.final (A.run (q i) (v j ++ t j))
  rw [eq]
  exact right j

/-- A five-state reader passing at depth at least four would color
every set of required cuts with four colors. The dead state is forced
by the forbidden factor 31, even without a full certificate. -/
theorem Passes.color_cuts {m k n : Nat} {A : Recognizer m}
    (p : A.Passes k) (deep : 4 ≤ k) (small : m ≤ 5) (u v : Fin n → List Tag)
    (occur : ∀ i, Factors A.accepts (u i ++ v i)) :
    ∃ color : Fin n → Fin 4, ∀ i j, run4 0 (u i ++ v j) = 6 → color i ≠ color j := by
  have passes (w : List Tag) (h : Factors A.accepts w) : run4 0 w ≠ 6 :=
    depth4_accepted ((p.2 w h).of_le deep)
  have missing : ¬ Factors A.accepts [3,1] :=
    fun h => passes _ h (by decide +kernel)
  obtain ⟨f, splice⟩ := A.color_factors missing u v occur
  refine ⟨fun i => ⟨(f i).val, by omega⟩, ?_⟩
  intro i j bad same
  have eq : f i = f j := Fin.ext (congrArg (@Fin.val 4) same)
  exact passes _ (splice i j eq) bad

end SmallMachine1494Symbolic.Recognizer
