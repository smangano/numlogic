import SmallMachine1494SymbolicDeterminism

/-!
# Repeating a segment between cuts of the same color

The colors are fixed along the whole word. If two cuts have the same
color, their intervening block is a loop in the reader. With both
outside contexts unchanged, *every* power must lift, including powers
that never occur as consecutive copies in the original word.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

/-- The single-loop condition on one coloring, at every exponent. -/
def PowerColors (w : List Tag) (k r : Nat) : Prop :=
  ∃ c : Nat → Fin r, SuccessorRule w c ∧ ∀ i j, i ≤ j → j ≤ w.length → c i = c j →
    ∀ n, LiftDepth k (w.take i ++ (List.replicate n ((w.drop i).take (j-i))).flatten ++ w.drop j)

namespace Power

variable (step : Nat → Tag → Nat) (dead : Nat)

/-- Try the suffix at each return. The loop state is threaded through
the search, so earlier copies need not be reread. -/
private def probe (y z : List Tag) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, q => (z.foldl step q == dead) || probe y z fuel (y.foldl step q)

private def ordered (w : List Tag) (i j : Nat) : Bool :=
  decide (i < j) && decide (j ≤ w.length) &&
    probe step dead ((w.drop i).take (j-i)) (w.drop j) 7 ((w.take i).foldl step 0)

/-- Symmetric conflict test. Search powers 0 through 6, inclusive. -/
def apart (w : List Tag) (i j : Nat) : Bool :=
  if i ≤ j then ordered step dead w i j else ordered step dead w j i

variable {step dead} {k r : Nat} {w : List Tag} {c : Nat → Fin r}

private theorem probe_sound {y z : List Tag} {fuel q : Nat}
    (good : ∀ n, z.foldl step ((List.replicate n y).flatten.foldl step q) ≠ dead)
    (h : probe step dead y z fuel q = true) : False := by
  induction fuel generalizing q with
  | zero => contradiction
  | succ fuel ih =>
    rw [probe, Bool.or_eq_true] at h
    rcases h with test | rest
    · exact good 0 (eq_of_beq test)
    · apply ih _ rest
      intro n
      simpa only [List.replicate_succ, List.flatten_cons, List.foldl_append] using good (n+1)

variable (filter : ∀ {v : List Tag}, LiftDepth k v → v.foldl step 0 ≠ dead)
    (powers : ∀ i j, i ≤ j → j ≤ w.length → c i = c j →
      ∀ n, LiftDepth k (w.take i ++ (List.replicate n ((w.drop i).take (j-i))).flatten ++ w.drop j))

include filter powers

private theorem ordered_sound {i j : Nat} (h : ordered step dead w i j = true) : c i ≠ c j := by
  intro same
  simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨lt, bound⟩, test⟩ := h
  apply probe_sound _ test
  intro n
  simpa only [List.foldl_append] using filter (powers i j (Nat.le_of_lt lt) bound same n)

theorem apart_sound {i j : Nat} (h : apart step dead w i j = true) : c i ≠ c j := by
  unfold apart at h
  split at h
  · exact ordered_sound filter powers h
  · exact Ne.symm (ordered_sound filter powers h)

end Power

end SmallMachine1494Symbolic
