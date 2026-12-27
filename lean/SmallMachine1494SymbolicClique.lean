import SmallMachine1494SymbolicDeepTable
import SmallMachine1494SymbolicIndividual

/-!
# Checking a depth-twelve obstruction on one word

An empty hint asks for rejection of the word itself. A ten-position
hint asks for a failed splice in at least one direction for each pair.
The cuts need not be sorted. Each one splits the same word in two.
-/

namespace SmallMachine1494Symbolic.Eleven
open SmallMachine1494Lift

private abbrev Split := Nat × List Tag

private def splitAt (w : List Tag) (i : Nat) : Split :=
  ((w.take i).foldl step12 0, w.drop i)

private def conflict (a b : Split) : Bool :=
  b.2.foldl step12 a.1 == 15 || a.2.foldl step12 b.1 == 15

private def complete : List Split → Bool
  | [] => true
  | a :: xs => xs.all (conflict a) && complete xs

def reject (w : List Tag) (cuts : List Nat) : Bool :=
  if cuts.isEmpty then w.foldl step12 0 == 15
  else cuts.length == 10 && complete (cuts.map (splitAt w))

private theorem complete_sound {xs : List Split} (h : complete xs = true) :
    xs.Pairwise (fun a b => conflict a b = true) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    rw [complete, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.mpr ⟨h.1, ih h.2⟩

theorem reject_sound (filter : ∀ {w : List Tag}, LiftDepth 12 w → w.foldl step12 0 ≠ 15)
    {w : List Tag} {cuts : List Nat} (ok : reject w cuts = true)
    (valid : LiftDepth 12 w) (paint : WordColorable w 12 9) : False := by
  unfold reject at ok
  split at ok
  · exact filter valid (eq_of_beq ok)
  rw [Bool.and_eq_true, beq_iff_eq] at ok
  have len := ok.1
  let pos (i : Fin cuts.length) := cuts[i.val]
  obtain ⟨c,good⟩ := paint cuts.length (fun i => w.take (pos i)) (fun i => w.drop (pos i))
    (fun i => by rw [List.take_append_drop]; exact List.infix_refl _)
  let f (i : Nat) := if h : i < cuts.length then (c ⟨i,h⟩).val else 0
  obtain ⟨i,j,lt,bound,same⟩ := Recognizer.collision 9 f (by
    intro t; unfold f; split
    · exact Fin.isLt _
    · decide)
  have hi : i < cuts.length := by omega
  have hj : j < cuts.length := by omega
  simp only [f, dif_pos hi, dif_pos hj] at same
  have eq : c ⟨i,hi⟩ = c ⟨j,hj⟩ := Fin.ext same
  have bad := List.pairwise_iff_getElem.mp (complete_sound ok.2) i j
    (by rw [List.length_map]; exact hi) (by rw [List.length_map]; exact hj) lt
  rw [List.getElem_map, List.getElem_map] at bad
  simp only [conflict, splitAt, Bool.or_eq_true, beq_iff_eq] at bad
  rcases bad with left | right
  · apply filter (good _ _ eq)
    rw [List.foldl_append]
    exact left
  · apply filter (good _ _ eq.symm)
    rw [List.foldl_append]
    exact right

end SmallMachine1494Symbolic.Eleven
