import OELGroupingMoves
import OELCoverageIndex
open SmallMachineSlow
open SmallMachineRegular (width)
open OELCoverage (Reader last Index Indexed)
open OELGrouping

namespace Test1494

def witness (_i _j : Fin 8) : Option Nat :=
  match _i.val with | 0 => (match _j.val with | 0 => some 0 | 1 => none | 2 => none | 3 => none | 4 => none | 5 => none | 6 => none | _ => none) | 1 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => some 1 | 4 => some 28 | 5 => none | 6 => none | _ => none) | 2 => (match _j.val with | 0 => none | 1 => some 4 | 2 => none | 3 => none | 4 => none | 5 => none | 6 => some 2 | _ => none) | 3 => (match _j.val with | 0 => some 3 | 1 => none | 2 => none | 3 => none | 4 => none | 5 => some 30 | 6 => none | _ => some 60) | 4 => (match _j.val with | 0 => none | 1 => some 6 | 2 => some 12 | 3 => none | 4 => none | 5 => none | 6 => some 25 | _ => none) | 5 => (match _j.val with | 0 => none | 1 => some 5 | 2 => none | 3 => none | 4 => none | 5 => none | 6 => some 92 | _ => none) | 6 => (match _j.val with | 0 => none | 1 => some 7 | 2 => none | 3 => none | 4 => none | 5 => none | 6 => none | _ => none) | _ => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => some 10 | 4 => some 20 | 5 => none | 6 => none | _ => some 172)

def graph : Graph 8 where
  move _i := match _i.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => -2 | 4 => -2 | 5 => -2 | 6 => 1 | _ => -2
  edge i j := (witness i j).isSome

def label (_i : Fin 14) : Fin 8 := match _i.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 0 | 5 => 3 | 6 => 0 | 7 => 4 | 8 => 5 | 9 => 6 | 10 => 0 | 11 => 7 | 12 => 0 | _ => 1
def reader : Reader 14 where
  root := 0
  step _i b := match _i.val with | 0 => if b = 0 then 1 else 2 | 1 => if b = 0 then 1 else 3 | 2 => if b = 0 then 4 else 5 | 3 => if b = 0 then 6 else 7 | 4 => if b = 0 then 1 else 8 | 5 => if b = 0 then 1 else 9 | 6 => if b = 0 then 10 else 11 | 7 => if b = 0 then 1 else 2 | 8 => if b = 0 then 1 else 2 | 9 => if b = 0 then 6 else 7 | 10 => if b = 0 then 12 else 13 | 11 => if b = 0 then 1 else 9 | 12 => if b = 0 then 1 else 2 | _ => if b = 0 then 4 else 11
  pay _ _ := 1
  finish _ := 0
  label u := (label u).val

def vertex (x : Nat) := label (last reader reader.root x)
def pairs : List (State × Fin 14) := [(0, 1), (1, 2), (1, 3), (2, 4), (0, 5), (2, 6), (0, 7), (0, 8), (1, 9), (0, 10), (0, 11), (0, 12), (1, 13)]
def tree : Index 14 := (.node (.node (.node (.node (.node (.node (.node .nil (⟨0, 1, 0, false⟩, -1) .nil) (⟨0, 1, 0, true⟩, -1) .nil) (⟨0, 1, 1, false⟩, -1) (.node .nil (⟨0, 1, 2, true⟩, -3) .nil)) (⟨0, 1, 3, true⟩, -3) (.node (.node .nil (⟨0, 1, 5, false⟩, -1) .nil) (⟨0, 1, 5, true⟩, -1) (.node .nil (⟨0, 1, 7, false⟩, -1) .nil))) (⟨0, 1, 7, true⟩, -1) (.node (.node (.node (.node .nil (⟨0, 1, 8, true⟩, -3) .nil) (⟨0, 1, 9, true⟩, -3) .nil) (⟨0, 1, 10, false⟩, -1) (.node .nil (⟨0, 1, 11, true⟩, -3) .nil)) (⟨0, 1, 12, false⟩, -1) (.node (.node .nil (⟨0, 1, 13, true⟩, -3) .nil) (⟨0, 5, 0, true⟩, -2) (.node .nil (⟨0, 5, 1, false⟩, -1) .nil)))) (⟨0, 5, 8, true⟩, -2) (.node (.node (.node (.node (.node .nil (⟨0, 5, 11, true⟩, -2) .nil) (⟨0, 7, 2, true⟩, -2) .nil) (⟨0, 7, 3, true⟩, -2) (.node .nil (⟨0, 7, 4, false⟩, -1) .nil)) (⟨0, 7, 6, false⟩, -1) (.node (.node .nil (⟨0, 7, 9, true⟩, -2) .nil) (⟨0, 7, 13, true⟩, -2) (.node .nil (⟨0, 8, 2, true⟩, -2) .nil))) (⟨0, 8, 4, false⟩, -1) (.node (.node (.node (.node .nil (⟨0, 8, 6, false⟩, -1) .nil) (⟨0, 8, 9, true⟩, -2) .nil) (⟨0, 10, 2, false⟩, -1) (.node .nil (⟨0, 10, 2, true⟩, -1) .nil)) (⟨0, 10, 9, false⟩, -1) (.node (.node .nil (⟨0, 10, 9, true⟩, -1) .nil) (⟨0, 11, 1, false⟩, -1) (.node .nil (⟨0, 11, 5, true⟩, -2) .nil))))) (⟨0, 11, 7, true⟩, -2) (.node (.node (.node (.node (.node (.node .nil (⟨0, 11, 11, true⟩, -2) .nil) (⟨0, 12, 2, true⟩, -2) .nil) (⟨0, 12, 4, false⟩, -1) (.node .nil (⟨0, 12, 6, false⟩, -1) .nil)) (⟨0, 12, 9, true⟩, -2) (.node (.node .nil (⟨1, 2, 0, false⟩, -1) .nil) (⟨1, 2, 0, true⟩, -1) (.node .nil (⟨1, 2, 8, false⟩, -1) .nil))) (⟨1, 2, 8, true⟩, -1) (.node (.node (.node (.node .nil (⟨1, 2, 11, false⟩, -1) .nil) (⟨1, 2, 11, true⟩, -1) .nil) (⟨1, 3, 2, false⟩, -1) (.node .nil (⟨1, 3, 2, true⟩, -1) .nil)) (⟨1, 3, 3, false⟩, -1) (.node (.node .nil (⟨1, 3, 3, true⟩, -1) .nil) (⟨1, 3, 9, false⟩, -1) (.node .nil (⟨1, 3, 9, true⟩, -1) .nil)))) (⟨1, 3, 13, false⟩, -1) (.node (.node (.node (.node (.node .nil (⟨1, 3, 13, true⟩, -1) .nil) (⟨1, 9, 3, false⟩, -1) .nil) (⟨1, 9, 3, true⟩, -1) (.node .nil (⟨1, 13, 5, false⟩, -1) .nil)) (⟨1, 13, 5, true⟩, -1) (.node (.node .nil (⟨1, 13, 7, false⟩, -1) .nil) (⟨1, 13, 7, true⟩, -1) (.node .nil (⟨2, 4, 2, false⟩, -1) .nil))) (⟨2, 4, 2, true⟩, -1) (.node (.node (.node (.node .nil (⟨2, 4, 9, false⟩, -1) .nil) (⟨2, 4, 9, true⟩, -1) .nil) (⟨2, 6, 5, false⟩, -1) (.node .nil (⟨2, 6, 5, true⟩, -1) .nil)) (⟨2, 6, 7, false⟩, -1) (.node (.node .nil (⟨2, 6, 7, true⟩, -1) .nil) (⟨2, 6, 11, false⟩, -1) (.node .nil (⟨2, 6, 11, true⟩, -1) .nil))))))
def potential (_i : Fin 8) : Int := match _i.val with | 0 => 0 | 1 => 3 | 2 => 9 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 6 | _ => 0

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


theorem excludes0 (x t : Nat) : trace 1494 x t ≠ [1, -2, -2, 1, 1, 1] :=
  tracks.excludes (by decide +kernel) x t
#print axioms excludes0

#print axioms bound
#print axioms realized
end Test1494
