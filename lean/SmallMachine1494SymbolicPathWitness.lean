import SmallMachine1494SymbolicIndividual
import SmallMachine1494SymbolicAnchors

/-!
# Exact minimum when each qualifying 1494 path chooses its own cuts

It suffices to check all splits of one complete word. The eighth word
of the earlier avoidance table has a five-color assignment on all 44
splits. This bounds the cost even if the cuts can be chosen after the
path is known. There is no assertion of a five-live-state reader.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

/-- A coloring of the actual positions of a word, including both ends. -/
def SplitColorable (w : List Tag) (d r : Nat) : Prop :=
  ∃ c : Fin (w.length + 1) → Fin r, ∀ i j, c i = c j →
    LiftDepth d (w.take i.val ++ w.drop j.val)

/-- Whole-word positions and arbitrarily chosen cuts of factors cost
the same. Extend each occurrence on both sides, then restrict the lift
of each long splice to its middle. -/
theorem wordColorable_iff_splits {w : List Tag} {d r : Nat} :
    WordColorable w d r ↔ SplitColorable w d r := by
  constructor
  · intro all
    apply all (w.length + 1) (fun i => w.take i.val) (fun i => w.drop i.val)
    intro i
    rw [List.take_append_drop]
    exact List.infix_refl _
  · rintro ⟨color,ok⟩ n u v occur
    have ext (i : Fin n) : ∃ a b, (a ++ u i) ++ (v i ++ b) = w := by
      obtain ⟨a,b,eq⟩ := occur i
      exact ⟨a,b,by simpa only [List.append_assoc] using eq⟩
    let a i := (ext i).choose
    let b i := (ext i).choose_spec.choose
    have eq (i) : (a i ++ u i) ++ (v i ++ b i) = w := (ext i).choose_spec.choose_spec
    let cut (i) : Fin (w.length + 1) := ⟨(a i ++ u i).length, by
      simp only [← eq i, List.length_append]; omega⟩
    have left (i) : w.take (cut i).val = a i ++ u i := by
      change w.take (a i ++ u i).length = _
      rw [← eq i]
      exact List.take_left
    have right (i) : w.drop (cut i).val = v i ++ b i := by
      change w.drop (a i ++ u i).length = _
      rw [← eq i]
      exact List.drop_left
    refine ⟨fun i => color (cut i), ?_⟩
    intro i j same
    have lift := ok (cut i) (cut j) same
    rw [left,right] at lift
    exact lift.segment ⟨a i,b j,by simp only [List.append_assoc]⟩

/-- In order from the empty prefix to the empty suffix. -/
def colors7471 : List (Fin 5) :=
  [1,3,4,0,2,1,2,1,4,3,4,2,4,0,4,0,3,4,3,3,2,2,1,0,2,3,2,1,3,2,2,3,4,0,4,3,2,1,4,0,3,2,1,0]

/-- A compact certificate for the six-lift test. Each entry gives the
color of one cut. Check all ordered pairs inside each color class. -/
def CheckSplits {r : Nat} (w : List Tag) (c : List (Fin (r+1))) : Prop :=
  c.length = w.length + 1 ∧
  ∀ i ∈ List.range c.length, ∀ j ∈ List.range c.length,
    c[i]? = c[j]? → run6 0 (w.take i ++ w.drop j) ≠ 11

theorem CheckSplits.sound {r : Nat} {w : List Tag} {c : List (Fin (r+1))}
    (checked : CheckSplits w c) : WordColorable w 6 (r+1) := by
  obtain ⟨len,ok⟩ := checked
  have bound (i : Fin (w.length+1)) : i.val < c.length := len.symm ▸ i.isLt
  apply wordColorable_iff_splits.mpr
  refine ⟨fun i => c[i.val]'(bound i), ?_⟩
  intro i j same
  apply accepted_depth6
  apply ok _ (List.mem_range.mpr (bound i)) _ (List.mem_range.mpr (bound j))
  rw [List.getElem?_eq_getElem (bound i), List.getElem?_eq_getElem (bound j)]
  exact congrArg some same

set_option maxHeartbeats 4000000 in
theorem word7471_five : WordColorable word7471 6 5 := by
  have checked : CheckSplits word7471 colors7471 := by unfold CheckSplits; decide +kernel
  exact checked.sound

theorem word7471_arrival :
    word7471.length = 43 ∧ First 4096 0 word7471 7471 ∧ LiftDepth 6 word7471 :=
  ⟨by decide +kernel, hits_first (by decide +kernel), accepted_depth6 (by decide +kernel)⟩

/-- Five live colors are necessary on every qualifying path. One path
suffices to show they are also the exact minimum over paths. -/
theorem individual_minimum_five {H d : Nat} (lo : 32 ≤ H) (hi : H ≤ 7471)
    (shallow : 4 ≤ d) (deep : d ≤ 6) :
    (∀ w z, Path 0 w z → H ≤ z → LiftDepth d w → ¬ WordColorable w d 4) ∧
    (∃ w z, First H 0 w z ∧ LiftDepth d w ∧ WordColorable w d 5) := by
  refine ⟨fun _ _ path high => word_not_four path (Nat.le_trans lo high) shallow, ?_⟩
  obtain ⟨_,first,lifts⟩ := word7471_arrival
  obtain ⟨v,z,pre,hit⟩ := first.path.1.first_prefix hi
  exact ⟨v,z,hit,(lifts.segment pre.isInfix).of_le deep,word7471_five.segment pre.isInfix deep⟩

end SmallMachine1494Symbolic
