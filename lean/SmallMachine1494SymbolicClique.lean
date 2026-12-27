import SmallMachine1494SymbolicDeepTable
import SmallMachine1494SymbolicIndividual

/-!
# Checking a cut obstruction on one word

An empty hint asks for rejection of the word itself. Otherwise the
hint must give one more cut than the color budget and a failed splice
in at least one direction for each pair. The cuts need not be sorted.
Each one splits the same word in two. Cache the filter state after the
left part, so only the right part is replayed for each splice.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

namespace Crossing

private abbrev Split := Nat × List Tag

private def splitAt (step : Nat → Tag → Nat) (w : List Tag) (i : Nat) : Split :=
  ((w.take i).foldl step 0, w.drop i)

private def conflict (step : Nat → Tag → Nat) (dead : Nat) (a b : Split) : Bool :=
  b.2.foldl step a.1 == dead || a.2.foldl step b.1 == dead

private def complete (step : Nat → Tag → Nat) (dead : Nat) : List Split → Bool
  | [] => true
  | a :: xs => xs.all (conflict step dead a) && complete step dead xs

def reject (step : Nat → Tag → Nat) (dead colors : Nat) (w : List Tag) (cuts : List Nat) : Bool :=
  if cuts.isEmpty then w.foldl step 0 == dead
  else cuts.length == colors + 1 && complete step dead (cuts.map (splitAt step w))

private theorem complete_sound {step : Nat → Tag → Nat} {dead : Nat} {xs : List Split}
    (h : complete step dead xs = true) :
    xs.Pairwise (fun a b => conflict step dead a b = true) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    rw [complete, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.mpr ⟨h.1, ih h.2⟩

theorem reject_sound {step : Nat → Tag → Nat} {dead colors d : Nat}
    (filter : ∀ {w : List Tag}, LiftDepth d w → w.foldl step 0 ≠ dead)
    {w : List Tag} {cuts : List Nat} (ok : reject step dead colors w cuts = true)
    (valid : LiftDepth d w) (paint : WordColorable w d colors) : False := by
  unfold reject at ok
  split at ok
  · exact filter valid (eq_of_beq ok)
  rw [Bool.and_eq_true, beq_iff_eq] at ok
  have len := ok.1
  let pos (i : Fin cuts.length) := cuts[i.val]
  obtain ⟨c,good⟩ := paint cuts.length (fun i => w.take (pos i)) (fun i => w.drop (pos i))
    (fun i => by rw [List.take_append_drop]; exact List.infix_refl _)
  -- For indices beyond the cut list, reuse the first cut's color.
  let f (i : Nat) := if h : i < cuts.length then c ⟨i,h⟩ else c ⟨0,by omega⟩
  obtain ⟨i,j,lt,bound,same⟩ := Recognizer.collision colors (fun t => (f t).val)
    (fun t => (f t).isLt)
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

end Crossing

namespace Eleven

/-- The depth-twelve replay uses the ten-cut test with nine colors. -/
def reject (w : List Tag) (cuts : List Nat) : Bool :=
  Crossing.reject step12 15 9 w cuts

theorem reject_sound (filter : ∀ {w : List Tag}, LiftDepth 12 w → w.foldl step12 0 ≠ 15)
    {w : List Tag} {cuts : List Nat} (ok : reject w cuts = true)
    (valid : LiftDepth 12 w) (paint : WordColorable w 12 9) : False :=
  Crossing.reject_sound filter ok valid paint

end Eleven
end SmallMachine1494Symbolic
