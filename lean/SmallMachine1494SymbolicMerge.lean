import SmallMachine1494SymbolicDetTransfer

/-!
# Excluding a merge by reading repeated labels

Identifying cuts i and i+d would make the intervening block a loop
in the deterministic reader. Every consecutive copy of that block
must return to the same color. Test both directed splices between
the first cut and each return, starting with the original pair.
-/

namespace SmallMachine1494Symbolic.Merge
open SmallMachine1494Lift

variable {w : List Tag} {r : Nat} {c : Nat → Fin r}

/-- Equal colors remain equal after reading identical labels. -/
theorem advance (rule : SuccessorRule w c) {i j n : Nat}
    (hi : i+n ≤ w.length) (hj : j+n ≤ w.length)
    (labels : (w.drop i).take n = (w.drop j).take n) (same : c i = c j) :
    c (i+n) = c (j+n) := by
  induction n with
  | zero => exact same
  | succ n ih =>
    have a : n < (w.drop i).length := by rw [List.length_drop]; omega
    have b : n < (w.drop j).length := by rw [List.length_drop]; omega
    rw [List.take_succ_eq_append_getElem a, List.take_succ_eq_append_getElem b,
      List.append_singleton_inj, List.getElem_drop, List.getElem_drop] at labels
    exact rule (i+n) (j+n) hi hj (ih (by omega) (by omega) labels.1) labels.2

variable (step : Nat → Tag → Nat) (dead : Nat)

private def failed (w : List Tag) (i j : Nat) : Bool :=
  (w.drop j).foldl step ((w.take i).foldl step 0) == dead

private def probe (w : List Tag) (i d : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, j =>
    failed step dead w i j || failed step dead w j i ||
      (decide (j+d ≤ w.length) && (w.drop i).take d == (w.drop j).take d &&
        probe w i d fuel (j+d))

private def ordered (w : List Tag) (i j : Nat) : Bool :=
  decide (i < j) && decide (j ≤ w.length) && probe step dead w i (j-i) (w.length-j+1) j

/-- A failed crossing, possibly after several copies of the block,
excludes this pair of cuts in either order. -/
def apart (w : List Tag) (i j : Nat) : Bool :=
  if i ≤ j then ordered step dead w i j else ordered step dead w j i

variable {step dead} {k : Nat} (filter : ∀ {v : List Tag}, LiftDepth k v → v.foldl step 0 ≠ dead)
    (rule : SuccessorRule w c)
    (splice : ∀ i j, i ≤ w.length → j ≤ w.length →
      c i = c j → LiftDepth k (w.take i ++ w.drop j))

include filter rule splice

private theorem probe_sound {i d : Nat} (hi : i+d ≤ w.length) (loop : c i = c (i+d))
    {fuel j : Nat} (hj : j ≤ w.length) (same : c i = c j)
    (h : probe step dead w i d fuel j = true) : False := by
  induction fuel generalizing j with
  | zero => contradiction
  | succ fuel ih =>
    rw [probe, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (left | right) | next
    · apply filter (splice i j (by omega) hj same)
      rw [List.foldl_append]
      exact eq_of_beq left
    · apply filter (splice j i hj (by omega) same.symm)
      rw [List.foldl_append]
      exact eq_of_beq right
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at next
      obtain ⟨⟨bound, labels⟩, rest⟩ := next
      exact ih bound (loop.trans (advance rule hi bound labels same)) rest

private theorem ordered_sound {i j : Nat} (h : ordered step dead w i j = true) : c i ≠ c j := by
  intro same
  simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨lt, bound⟩, test⟩ := h
  have loop : c i = c (i+(j-i)) := by rwa [Nat.add_sub_of_le (Nat.le_of_lt lt)]
  exact probe_sound filter rule splice (by omega) loop bound same test

theorem apart_sound {i j : Nat} (h : apart step dead w i j = true) : c i ≠ c j := by
  unfold apart at h
  split at h
  · exact ordered_sound filter rule splice h
  · exact Ne.symm (ordered_sound filter rule splice h)

end SmallMachine1494Symbolic.Merge
