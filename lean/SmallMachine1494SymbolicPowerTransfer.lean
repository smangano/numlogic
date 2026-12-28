import SmallMachine1494SymbolicPower
import SmallMachine1494SymbolicClosedRay

/-!
# One occurrence supplies all power tests

A closed record ray permits every route in its observed color graph.
Each factor therefore admits a *single* choice of colors for the
successor rule and for pumping every intervening loop in its context.
-/

namespace SmallMachine1494Symbolic.RecordRay
open SmallMachine1494Lift

variable {D r : Nat} {p : RecordRay D r} {left w right : List Tag}

private theorem subroute (read : Reads p.tag (left ++ w ++ right)) (i j : Nat)
    (ij : i ≤ j) (bound : j ≤ w.length) :
    p.Route (p.color (left.length+i)) ((w.drop i).take (j-i)) (p.color (left.length+j)) := by
  have part : left ++ w.take i ++ (w.drop i).take (j-i) = left ++ w.take j := by
    rw [List.append_assoc, ← List.take_add, Nat.add_sub_of_le ij]
  have pre : Reads p.tag (left ++ w.take i ++ (w.drop i).take (j-i)) := by
    rw [part]
    rw [← List.take_append_drop j w, ← List.append_assoc, List.append_assoc _ (w.drop j)] at read
    intro t ht
    have h := read t (by simp only [List.length_append] at *; omega)
    rwa [List.getElem_append_left ht] at h
  have path := Route.segment pre
  rw [part, List.length_append, List.length_append, List.length_take_of_le (by omega : i ≤ w.length),
      List.length_take_of_le bound] at path
  exact path

theorem Route.repeat_loop {q : Fin r} (loop : p.Route q w q) (n : Nat) :
    p.Route q (List.replicate n w).flatten q := by
  induction n with
  | zero => exact .nil q
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact loop.append ih

theorem Closed.power_colors (h : p.Closed) (read : Reads p.tag (left ++ w ++ right)) (k : Nat) :
    PowerColors w k r := by
  refine ⟨fun i => p.color (left.length+i), ?_, ?_⟩
  · have label (i : Nat) (hi : i < w.length) : w[i] = p.tag (left.length+i) := by
      have lt : left.length+i < (left ++ w).length := by simpa
      have atI := read (left.length+i) (by simp; omega)
      rw [List.getElem_append_left lt, List.getElem_append_right (Nat.le_add_right _ _)] at atI
      simpa using atI
    apply successorRule_iff.mpr
    refine ⟨p.step, ?_⟩
    intro i hi
    rw [← Nat.add_assoc, p.next, label i hi]
  · intro i j ij bound same n
    have first := subroute read 0 i (Nat.zero_le _) (Nat.le_trans ij bound)
    have block := subroute read i j ij bound
    have last := subroute read j w.length bound (Nat.le_refl _)
    rw [List.drop_zero, Nat.sub_zero] at first
    rw [← List.length_drop, List.take_length] at last
    change p.color (left.length+i) = p.color (left.length+j) at same
    rw [← same] at block last
    exact h ((first.append (block.repeat_loop n)).append last) k

end SmallMachine1494Symbolic.RecordRay
