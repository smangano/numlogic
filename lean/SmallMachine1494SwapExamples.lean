import SmallMachine1494Swap

/-!
# Four patterns, four witnesses

All four runs from Claude's classification occur on four-tick cyclic
columns with two free lower columns. Separately, each occurs in a finite
window on two actual integer trajectories at bit 9.

The free lower columns need not be legal bottoms. The integer trajectories
are compared on six ticks only. Neither family is asserted to give cycles
of integers, two shifts of the same orbit, or completions of boundary B.
-/

namespace SmallMachine1494SwapExamples
open SmallMachine1494BoundaryInvariant
open SmallMachine1494Swap (SwapA SwapB TwoBelow Run)

inductive Pattern where
  | a | aa | ab | aba

/-- Exactly the indicated run starts at tick one, bounded by agreements. -/
def HasPattern (p : Pattern) (c d : Column) : Prop :=
  c 0 = d 0 ∧ SwapA (c 1) (d 1) ∧
  match p with
  | .a => c 2 = d 2
  | .aa => SwapA (c 2) (d 2) ∧ c 3 = d 3
  | .ab => SwapB (c 2) (d 2) ∧ c 3 = d 3
  | .aba => SwapB (c 2) (d 2) ∧ SwapA (c 3) (d 3) ∧ c 4 = d 4

instance (p : Pattern) (c d : Column) : Decidable (HasPattern p c d) := by
  cases p <;> unfold HasPattern <;> infer_instance

theorem has_run {p : Pattern} {c d : Column} (h : HasPattern p c d) :
    c 0 = d 0 ∧ Run c d 1 := by
  refine ⟨h.1,h.2.1,?_⟩
  cases p
  · exact Or.inl h.2.2
  · exact Or.inr (Or.inl h.2.2)
  · exact Or.inr (Or.inr (Or.inl h.2.2))
  · exact Or.inr (Or.inr (Or.inr h.2.2))

private def word (a b c d : Cell) : Column := fun t =>
  [a,b,c,d][t%4]'(by change t%4 < 4; omega)

private theorem word_repeats (a b c d : Cell) : Repeats (word a b c d) 4 := by
  intro t
  simp only [word,Nat.add_mod_right]

/-- Left and right lower words. Each entry is (state, emission). -/
private def free (p : Pattern) : Column × Column :=
  let x := word (1,1) (0,1) (0,1) (0,0)
  let y := word (1,1) (0,1) (1,0) (1,0)
  match p with
  | .a   => (x,word (0,0) (0,0) (0,0) (0,0))
  | .aa  => (x,word (0,0) (1,1) (0,1) (0,1))
  | .ab  => (y,word (0,0) (1,1) (0,1) (1,0))
  | .aba => (y,word (0,1) (1,1) (0,1) (0,1))

private theorem free_repeats (p : Pattern) :
    Repeats (free p).1 4 ∧ Repeats (free p).2 4 := by
  cases p <;> exact ⟨word_repeats _ _ _ _,word_repeats _ _ _ _⟩

private theorem four (p : Pattern) :
    let c := up (up (free p).1)
    let d := up (up (free p).2)
    HasPattern p c d ∧ ∀ i : Fin 4, up c i.val = up d i.val := by
  cases p <;> decide +kernel

/-- The four possibilities are sharp under the hypotheses of classify. -/
theorem cyclic_example (p : Pattern) :
    ∃ c d, TwoBelow c ∧ TwoBelow d ∧ Repeats c 4 ∧ Repeats d 4 ∧
      up c = up d ∧ HasPattern p c d := by
  have a := (free_repeats p).1.upward.upward
  have b := (free_repeats p).2.upward.upward
  refine ⟨_,_,⟨_,rfl⟩,⟨_,rfl⟩,a,b,?_,(four p).1⟩
  funext t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t < 4
    · exact (four p).2 ⟨t,small⟩
    rw [← Nat.sub_add_cancel (show 4 ≤ t by omega),a.upward,b.upward]
    exact ih (t-4) (by omega)

/-- Two starts whose low-to-high scans exhibit each local pattern. -/
def starts : Pattern → Nat × Nat
  | .a   => (104,1)
  | .aa  => (104,44)
  | .ab  => (10636,10306)
  | .aba => (2114,2092)

/-- At cut 9 both scans read the same six input bits and leave the same
six states above the cut. Thus at cut 10 the first five full cells agree.
We need not assume that the scans agree there at later ticks. -/
theorem integer_example (p : Pattern) :
    let x := (starts p).1
    let y := (starts p).2
    HasPattern p (column x 9) (column y 9) ∧
    (∀ t : Fin 6, decode (column x 9 t.val) = decode (column y 9 t.val) ∧
      (column x 10 t.val).1 = (column y 10 t.val).1) ∧
    (∀ t : Fin 5, column x 10 t.val = column y 10 t.val) := by
  cases p <;> decide +kernel

end SmallMachine1494SwapExamples
