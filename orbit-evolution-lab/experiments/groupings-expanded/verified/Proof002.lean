import OELGroupingMoves
import OELCoverageIndex
open SmallMachineSlow
open SmallMachineRegular (width)
open OELCoverage (Reader last Index Indexed)
open OELGrouping

namespace Test1494

def witness (_i _j : Fin 6) : Option Nat :=
  match _i.val with | 0 => (match _j.val with | 0 => some 0 | 1 => none | 2 => none | 3 => none | 4 => none | _ => none) | 1 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => some 1 | 4 => none | _ => none) | 2 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => some 2 | _ => none) | 3 => (match _j.val with | 0 => some 3 | 1 => none | 2 => some 12 | 3 => some 10 | 4 => some 24 | _ => some 20) | 4 => (match _j.val with | 0 => none | 1 => some 4 | 2 => none | 3 => none | 4 => none | _ => none) | _ => (match _j.val with | 0 => none | 1 => some 6 | 2 => none | 3 => none | 4 => none | _ => none)

def graph : Graph 6 where
  move _i := match _i.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => -2 | 4 => 1 | _ => -2
  edge i j := (witness i j).isSome

def label (_i : Fin 19) : Fin 6 := match _i.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 2 | 5 => 0 | 6 => 3 | 7 => 4 | 8 => 0 | 9 => 5 | 10 => 0 | 11 => 3 | 12 => 0 | 13 => 0 | 14 => 0 | 15 => 1 | 16 => 0 | 17 => 0 | _ => 0
def reader : Reader 19 where
  root := 0
  step _i b := match _i.val with | 0 => if b = 0 then 1 else 2 | 1 => if b = 0 then 3 else 4 | 2 => if b = 0 then 5 else 6 | 3 => if b = 0 then 3 else 7 | 4 => if b = 0 then 8 else 9 | 5 => if b = 0 then 3 else 9 | 6 => if b = 0 then 3 else 7 | 7 => if b = 0 then 10 else 11 | 8 => if b = 0 then 12 else 6 | 9 => if b = 0 then 3 else 2 | 10 => if b = 0 then 13 else 6 | 11 => if b = 0 then 14 else 15 | 12 => if b = 0 then 16 else 2 | 13 => if b = 0 then 17 else 15 | 14 => if b = 0 then 1 else 4 | 15 => if b = 0 then 18 else 6 | 16 => if b = 0 then 14 else 15 | 17 => if b = 0 then 3 else 2 | _ => if b = 0 then 1 else 11
  pay _ _ := 1
  finish _ := 0
  label u := (label u).val

def vertex (x : Nat) := label (last reader reader.root x)
def pairs : List (State × Fin 19) := [(0, 1), (1, 2), (0, 3), (1, 4), (2, 5), (0, 6), (1, 7), (2, 8), (0, 9), (2, 10), (0, 11), (0, 12), (0, 13), (0, 14), (1, 15), (0, 16), (0, 17), (2, 18)]
def tree : Index 19 := (.node (.node (.node (.node (.node (.node (.node .nil (⟨0, 1, 0, false⟩, -1) .nil) (⟨0, 1, 0, true⟩, -1) .nil) (⟨0, 1, 4, true⟩, -4) (.node .nil (⟨0, 1, 7, true⟩, -4) .nil)) (⟨0, 1, 11, false⟩, -1) (.node (.node (.node .nil (⟨0, 1, 11, true⟩, -1) .nil) (⟨0, 1, 16, false⟩, -1) .nil) (⟨0, 1, 17, false⟩, -1) (.node .nil (⟨0, 3, 0, true⟩, -2) .nil))) (⟨0, 3, 1, false⟩, -1) (.node (.node (.node (.node .nil (⟨0, 3, 2, true⟩, -3) .nil) (⟨0, 3, 3, false⟩, -1) .nil) (⟨0, 3, 4, true⟩, -5) (.node .nil (⟨0, 3, 6, false⟩, -1) .nil)) (⟨0, 3, 6, true⟩, -1) (.node (.node (.node .nil (⟨0, 3, 7, true⟩, -5) .nil) (⟨0, 3, 9, true⟩, -3) .nil) (⟨0, 3, 11, true⟩, -2) (.node .nil (⟨0, 3, 14, false⟩, -1) .nil)))) (⟨0, 3, 15, true⟩, -3) (.node (.node (.node (.node (.node .nil (⟨0, 6, 0, true⟩, -2) .nil) (⟨0, 6, 1, false⟩, -1) .nil) (⟨0, 6, 3, false⟩, -1) (.node .nil (⟨0, 6, 6, true⟩, -2) .nil)) (⟨0, 6, 9, true⟩, -2) (.node (.node (.node .nil (⟨0, 6, 11, true⟩, -2) .nil) (⟨0, 6, 14, false⟩, -1) .nil) (⟨0, 9, 2, true⟩, -2) (.node .nil (⟨0, 9, 5, false⟩, -1) .nil))) (⟨0, 9, 15, true⟩, -2) (.node (.node (.node (.node .nil (⟨0, 9, 18, false⟩, -1) .nil) (⟨0, 11, 4, true⟩, -2) .nil) (⟨0, 11, 7, true⟩, -2) (.node .nil (⟨0, 11, 8, false⟩, -1) .nil)) (⟨0, 11, 10, false⟩, -1) (.node (.node (.node .nil (⟨0, 12, 7, false⟩, -1) .nil) (⟨0, 12, 7, true⟩, -1) .nil) (⟨0, 13, 2, false⟩, -1) (.node .nil (⟨0, 13, 2, true⟩, -1) .nil))))) (⟨0, 13, 15, false⟩, -1) (.node (.node (.node (.node (.node (.node .nil (⟨0, 13, 15, true⟩, -1) .nil) (⟨0, 14, 4, true⟩, -3) .nil) (⟨0, 14, 7, true⟩, -3) (.node .nil (⟨0, 14, 12, false⟩, -1) .nil)) (⟨0, 14, 13, false⟩, -1) (.node (.node (.node .nil (⟨0, 16, 7, true⟩, -2) .nil) (⟨0, 16, 10, false⟩, -1) .nil) (⟨0, 17, 2, true⟩, -2) (.node .nil (⟨0, 17, 5, false⟩, -1) .nil))) (⟨0, 17, 15, true⟩, -2) (.node (.node (.node (.node .nil (⟨0, 17, 18, false⟩, -1) .nil) (⟨1, 2, 0, false⟩, -1) .nil) (⟨1, 2, 0, true⟩, -1) (.node .nil (⟨1, 2, 9, false⟩, -1) .nil)) (⟨1, 2, 9, true⟩, -1) (.node (.node (.node .nil (⟨1, 2, 11, false⟩, -1) .nil) (⟨1, 2, 11, true⟩, -1) .nil) (⟨1, 4, 2, false⟩, -1) (.node .nil (⟨1, 4, 2, true⟩, -1) .nil)))) (⟨1, 4, 15, false⟩, -1) (.node (.node (.node (.node (.node .nil (⟨1, 4, 15, true⟩, -1) .nil) (⟨1, 7, 4, false⟩, -1) .nil) (⟨1, 7, 4, true⟩, -1) (.node .nil (⟨1, 7, 7, false⟩, -1) .nil)) (⟨1, 7, 7, true⟩, -1) (.node (.node (.node .nil (⟨1, 15, 6, false⟩, -1) .nil) (⟨1, 15, 6, true⟩, -1) .nil) (⟨2, 5, 2, false⟩, -1) (.node .nil (⟨2, 5, 2, true⟩, -1) .nil))) (⟨2, 5, 15, false⟩, -1) (.node (.node (.node (.node .nil (⟨2, 5, 15, true⟩, -1) .nil) (⟨2, 8, 6, false⟩, -1) .nil) (⟨2, 8, 6, true⟩, -1) (.node .nil (⟨2, 10, 9, false⟩, -1) .nil)) (⟨2, 10, 9, true⟩, -1) (.node (.node (.node .nil (⟨2, 10, 11, false⟩, -1) .nil) (⟨2, 10, 11, true⟩, -1) .nil) (⟨2, 18, 7, false⟩, -1) (.node .nil (⟨2, 18, 7, true⟩, -1) .nil))))))
def potential (_i : Fin 6) : Int := match _i.val with | 0 => 0 | 1 => 3 | 2 => 9 | 3 => 0 | 4 => 6 | _ => 0

theorem exactMoves : MoveCheck 1494 reader (fun u => graph.move (label u)) pairs := by
  decide +kernel
theorem complete : Indexed 1494 reader (fun _ => true) graph.table tree 0 := by
  decide +kernel
theorem tracks : Tracks 1494 graph vertex :=
  of_coverage complete.checked.sound (fun _ => rfl) exactMoves.sound

-- No fictitious edges. A concrete input witnesses each submitted pair.
theorem realized : ∀ i j, graph.edge i j = true →
    let x := (witness i j).getD 0
    vertex x = i ∧ vertex (tick 1494 x) = j := by
  decide +kernel

theorem feasible : Certificate graph (1) 4 9 potential := by decide +kernel
theorem bound (x t : Nat) :
    4 * ((width (run 1494 x t) : Int) - width x) ≤ (1) * t + 9 :=
  tracks.bound feasible x t


theorem excludes0 (x t : Nat) : trace 1494 x t ≠ [1, -2, 1, -2] :=
  tracks.excludes (by decide +kernel) x t
#print axioms excludes0

theorem excludes1 (x t : Nat) : trace 1494 x t ≠ [1, 1, 1, 1] :=
  tracks.excludes (by decide +kernel) x t
#print axioms excludes1

#print axioms bound
#print axioms realized
end Test1494
