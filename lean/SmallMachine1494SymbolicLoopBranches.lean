import SmallMachine1494SymbolicTwoLoops

/-!
# Infinite branches versus all finite choices

A branch is fixed before choosing its lift history. No compatibility
between the histories of two different branches is asserted.
-/

namespace SmallMachine1494Symbolic.TwoLoops
open SmallMachine1494Lift

variable {x a b : List Tag}

private theorem append (a b : List Tag) (s t : List Bool) :
    encode a b (s ++ t) = encode a b s ++ encode a b t := by
  induction s with
  | nil => rfl
  | cons bit s ih => simp only [List.cons_append, encode, ih, List.append_assoc]

/-- Write the real prefix, then the first n choices. -/
def node (x a b : List Tag) (s : Nat → Bool) (n : Nat) : List Tag :=
  x ++ encode a b ((List.range n).map s)

theorem nested {i j : Nat} (s : Nat → Bool) (le : i ≤ j) :
    node x a b s i <+: node x a b s j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold node
  rw [List.range_add,List.map_append,append,← List.append_assoc]
  exact ⟨_,rfl⟩

/-- The (i+1)st node already determines label i if blocks are nonempty. -/
def branch (x a b : List Tag) (s : Nat → Bool) (i : Nat) : Tag :=
  (node x a b s (i+1))[i]?.getD 0

private theorem grows (pos : 0 < a.length) (len : a.length = b.length)
    (x : List Tag) (s : Nat → Bool) (n : Nat) : n ≤ (node x a b s n).length := by
  rw [node,List.length_append,encode_length len,List.length_map,List.length_range]
  exact Nat.le_trans (Nat.le_mul_of_pos_right n pos) (Nat.le_add_left _ _)

theorem reads_node (pos : 0 < a.length) (len : a.length = b.length)
    (x : List Tag) (s : Nat → Bool) (n : Nat) :
    Reads (branch x a b s) (node x a b s n) := by
  intro i hi
  have enough : i < (node x a b s (i+1)).length := grows pos len x s _
  rw [branch,List.getElem?_eq_getElem enough,Option.getD_some]
  rcases Nat.le_total n (i+1) with le | le
  · exact (nested s le).getElem hi
  · exact ((nested s le).getElem enough).symm

theorem branch_injective (x : List Tag) (diff : a ≠ b) (len : a.length = b.length) :
    Function.Injective (branch x a b) := by
  have pos : 0 < a.length := by
    apply Nat.pos_of_ne_zero
    intro h
    exact diff ((List.length_eq_zero_iff.mp h).trans
      (List.length_eq_zero_iff.mp (len.symm.trans h)).symm)
  intro s t eq
  funext i
  have left := reads_node pos len x s (i+1)
  have right := reads_node pos len x t (i+1)
  rw [eq] at left
  have same : (node x a b s (i+1)).length = (node x a b t (i+1)).length := by
    simp only [node,List.length_append,encode_length len,List.length_map]
  have e := (left.prefix_of right (Nat.le_of_eq same)).eq_of_length same
  have bits := injective diff len (List.append_cancel_left e)
  have last := congrArg (fun v : List Bool => v[i]?) bits
  simpa using last

/-- Infinite branches give exactly the same test as finite blocks of
unrestricted length and depth. -/
theorem tree_iff_histories (x : List Tag) (pos : 0 < a.length)
    (len : a.length = b.length) :
    Tree x a b ↔ ∀ s : Nat → Bool, LiftHistory (branch x a b s) := by
  constructor
  · intro h s
    apply AllPrefixesLift.history
    intro w read d
    have sub := read.prefix_of (reads_node pos len x s w.length) (grows pos len x s _)
    exact (h _ d).segment sub.isInfix
  · intro all bits d
    let s (i : Nat) := bits[i]?.getD false
    have head : (List.range bits.length).map s = bits := by
      apply List.ext_getElem (by simp)
      intro i _ hi
      rw [List.getElem_map,List.getElem_range]
      simp only [s,List.getElem?_eq_getElem hi,Option.getD_some]
    have sub := reads_node pos len x s bits.length
    unfold node at sub
    rw [head] at sub
    exact (liftHistory_iff.mp (all s)) sub d

end SmallMachine1494Symbolic.TwoLoops
