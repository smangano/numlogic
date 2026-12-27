import SmallMachine1494SymbolicPlateau
import SmallMachine1494SymbolicSix

/-!
# Five colors suffice for all compulsory cuts through height 4096 and depth six

A color lists possible depth-six filter states after reading the left
part of a cut. To use the color, the actual state must be on its list
and the right part must pass from every listed state. Two cuts using
the same color can therefore exchange their right parts.

The five lists can overlap. This supplies a coloring of cuts, without
asserting that the colors form a deterministic reader.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

private def palette : Fin 5 → List Nat
  | 0 => [0,3,8,12]
  | 1 => [0,1,4,5,9,13,17]
  | 2 => [7,8,10,18,22]
  | 3 => [10,12,18,19]
  | _ => [2]

private def fits (u v : List Tag) (c : Fin 5) : Prop :=
  run6 0 u ∈ palette c ∧ ∀ q ∈ palette c, run6 q v ≠ 11

/-- All 54 cuts, including each empty left or right part. -/
private theorem covered : ∀ w ∈ tops, ∀ i ∈ List.range (w.length + 1),
    ∃ c : Fin 5, fits (w.take i) (w.drop i) c := by
  unfold fits
  decide +kernel

private theorem top_color {u v : List Tag} (mem : u ++ v ∈ tops) :
    ∃ c : Fin 5, fits u v c := by
  have h := covered _ mem u.length (List.mem_range.mpr (by rw [List.length_append]; omega))
  rwa [List.take_left, List.drop_left] at h

private theorem select_colors {n : Nat} (R : Fin n → Fin 5 → Prop)
    (h : ∀ i, ∃ c, R i c) : ∃ c : Fin n → Fin 5, ∀ i, R i (c i) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨first, ok⟩ := h 0
    obtain ⟨rest, others⟩ := ih (fun i => R i.succ) (fun i => h i.succ)
    refine ⟨Fin.cases first rest, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact ok
    | succ i => exact others i

/-- Extend each compulsory cut to a top word and color that extended cut.
A lift of any same-color splice restricts to a lift of the original splice. -/
theorem compulsory_five_colorable {H d n : Nat} (hi : H ≤ 4096) (depth : d ≤ 6)
    (u v : Fin n → List Tag) (must : ∀ i, Compulsory H d (u i ++ v i)) :
    ∃ c : Fin n → Fin 5, ∀ i j, c i = c j → LiftDepth d (u i ++ v j) := by
  let R (i : Fin n) (c : Fin 5) := ∃ a b, fits (a ++ u i) (v i ++ b) c
  have available (i : Fin n) : ∃ c, R i c := by
    obtain ⟨_, mem, a, b, rfl⟩ := (must i).below_top hi depth
    have full : (a ++ u i) ++ (v i ++ b) ∈ tops := by
      simpa only [List.append_assoc] using mem
    obtain ⟨c, h⟩ := top_color full
    exact ⟨c, a, b, h⟩
  obtain ⟨c, ok⟩ := select_colors R available
  refine ⟨c, ?_⟩
  intro i j same
  obtain ⟨a, _, left, _⟩ := ok i
  obtain ⟨_, b, _, right⟩ := ok j
  have pass : run6 0 ((a ++ u i) ++ (v j ++ b)) ≠ 11 := by
    rw [run6_append]
    exact right _ (same ▸ left)
  apply ((accepted_depth6 pass).of_le depth).segment
  exact ⟨a, b, by simp only [List.append_assoc]⟩

/-- Every finite list of compulsory cuts can be colored, with all
same-color crossings admitting d free lifts. -/
def CutsColorable (H d r : Nat) : Prop :=
  ∀ (n : Nat) (u v : Fin n → List Tag), (∀ i, Compulsory H d (u i ++ v i)) →
    ∃ c : Fin n → Fin r, ∀ i j, c i = c j → LiftDepth d (u i ++ v j)

/-- Exact for cut conflicts, without a claim that any coloring is a DFA. -/
theorem compulsory_chromatic_five {H d : Nat} (lo : 32 ≤ H) (hi : H ≤ 4096)
    (shallow : 4 ≤ d) (deep : d ≤ 6) :
    CutsColorable H d 5 ∧ ¬ CutsColorable H d 4 := by
  refine ⟨fun _ => compulsory_five_colorable hi deep, ?_⟩
  intro four
  obtain ⟨u,v,required,impossible⟩ := seven_on_each
  have must (i : Fin 7) : Compulsory H d (u i ++ v i) := by
    intro w z path high lifts
    exact required w z path (Nat.le_trans lo high) (depth4_accepted (lifts.of_le shallow)) i
  obtain ⟨c,ok⟩ := four 7 u v must
  exact impossible c fun i j bad same => depth4_accepted ((ok i j same).of_le shallow) bad

end SmallMachine1494Symbolic
