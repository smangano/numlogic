import SmallMachine1494SymbolicFilter15
import SmallMachine1494SymbolicDetBlock
import SmallMachine1494SymbolicThirteenCover

/-!
# Thirteen states are necessary for a full symbolic lift certificate

A reader with at most twelve states supplies a record word at depth
fifteen, with gaps at most sixteen and at most eleven live colors.
Ordinary cut conflicts suffice on most branches. The remaining eight
arrivals all contain one block that cannot satisfy determinism, even
using just its depth-fourteen conflicts. The exhaustive proof accounts
for both controls and allows returns to row zero within the deadlines.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

/-- A single deterministic coloring already covers arbitrary
subword cuts. Pick an occurrence for each cut, splice the full word
there, then discard the unused left and right contexts. -/
theorem DeterministicColors.word_colorable {w : List Tag} {d r : Nat}
    (h : DeterministicColors w d r) : WordColorable w d r := by
  obtain ⟨c, _, splice⟩ := h
  intro n u v occ
  let p (i : Fin n) := (occ i).choose
  let s (i : Fin n) := (occ i).choose_spec.choose
  let a (i : Fin n) := p i ++ u i
  let b (i : Fin n) := v i ++ s i
  have eq (i : Fin n) : w = a i ++ b i := by
    have e : p i ++ (u i ++ v i) ++ s i = w := (occ i).choose_spec.choose_spec
    simpa only [a, b, List.append_assoc] using e.symm
  have le (i : Fin n) : (a i).length ≤ w.length := by rw [eq i]; simp
  refine ⟨fun i => c (a i).length, ?_⟩
  intro i j same
  have good := splice _ _ (le i) (le j) same
  have left : w.take (a i).length = a i := by rw [eq i, List.take_left]
  have right : w.drop (a j).length = b j := by rw [eq j, List.drop_left]
  rw [left,right] at good
  exact good.segment ⟨p i, s j, by simp only [a, b, List.append_assoc]⟩

theorem DeterministicColors.live {w : List Tag} {d r : Nat}
    (h : DeterministicColors w d r) : LiftDepth d w := by
  obtain ⟨_, _, splice⟩ := h
  simpa using splice 0 0 (Nat.zero_le _) (Nat.zero_le _) rfl

namespace Thirteen

theorem factor_not_eleven {w : List Tag} {d : Nat}
    (sub : block <:+: w) (hd : 14 ≤ d) : ¬ DeterministicColors w d 11 :=
  fun paint => block_not_eleven depth14_accepted (paint.segment sub hd)

/-- In particular, all three words passing the ordinary eleven-color
test are excluded, with any additional left or right context. -/
theorem no_deterministic_extension (p s : List Tag) :
    ¬ DeterministicColors (p ++ Twelve.core ++ [3,0,0,0] ++ s) 15 11 := by
  apply factor_not_eleven _ (by decide)
  refine ⟨p, Twelve.core.drop 67 ++ [3,0,0,0] ++ s, ?_⟩
  simp only [block, List.append_assoc]
  rw [← List.append_assoc (Twelve.core.take 67), List.take_append_drop]

end Thirteen

/-- Every depth-15 arrival within the record deadlines needs more
than eleven deterministic colors, even on that single word. -/
theorem record_not_eleven {u : List Tag} (walk : Walk 16 32768 1 2 16 u) :
    ¬ DeterministicColors (1 :: u) 15 11 :=
  fun det => Thirteen.covered
    ⟨depth15_accepted, Thirteen.block_not_eleven depth14_accepted⟩
    u walk det.live ⟨det.word_colorable,det⟩

/-- This is a necessary size bound. It does not assert that there is
a finite reader whose language satisfies full symbolic closure. -/
theorem Recognizer.at_least_thirteen {m : Nat} (A : Recognizer m) (c : Certificate A.accepts) :
    13 ≤ m := by
  by_cases small : m ≤ 12
  · obtain ⟨u,walk,_,_,det⟩ := A.spaced_deterministic c small (by decide) 15
    exact (record_not_eleven walk det).elim
  · omega

end SmallMachine1494Symbolic
