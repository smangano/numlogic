import OELGroupingMoves
import OELCoverageIndex
open SmallMachineSlow
open SmallMachineRegular (width)
open OELCoverage (Reader last Index Indexed)
open OELGrouping

namespace Test1494

def witness (_i _j : Fin 6) : Option Nat :=
  match _i.val with | 0 => (match _j.val with | 0 => some 0 | 1 => none | 2 => none | 3 => none | 4 => none | _ => none) | 1 => (match _j.val with | 0 => none | 1 => none | 2 => some 1 | 3 => none | 4 => some 2 | _ => some 4) | 2 => (match _j.val with | 0 => some 3 | 1 => some 6 | 2 => some 201 | 3 => some 29 | 4 => some 25 | _ => some 1609) | 3 => (match _j.val with | 0 => none | 1 => some 5 | 2 => some 10 | 3 => some 30 | 4 => some 92 | _ => some 46) | 4 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => none | _ => some 7) | _ => (match _j.val with | 0 => none | 1 => none | 2 => some 14 | 3 => none | 4 => none | _ => none)

def graph : Graph 6 where
  move _i := match _i.val with | 0 => 0 | 1 => 1 | 2 => -2 | 3 => -2 | 4 => 1 | _ => 1
  edge i j := (witness i j).isSome

def label (_i : Fin 18) : Fin 6 := match _i.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 0 | 5 => 2 | 6 => 0 | 7 => 2 | 8 => 3 | 9 => 4 | 10 => 0 | 11 => 3 | 12 => 5 | 13 => 5 | 14 => 0 | 15 => 4 | 16 => 2 | _ => 2
def reader : Reader 18 where
  root := 0
  step _i b := match _i.val with | 0 => if b = 0 then 1 else 2 | 1 => if b = 0 then 1 else 3 | 2 => if b = 0 then 4 else 5 | 3 => if b = 0 then 6 else 7 | 4 => if b = 0 then 1 else 8 | 5 => if b = 0 then 1 else 9 | 6 => if b = 0 then 10 else 11 | 7 => if b = 0 then 1 else 12 | 8 => if b = 0 then 1 else 13 | 9 => if b = 0 then 6 else 8 | 10 => if b = 0 then 14 else 2 | 11 => if b = 0 then 1 else 15 | 12 => if b = 0 then 4 else 11 | 13 => if b = 0 then 4 else 16 | 14 => if b = 0 then 1 else 2 | 15 => if b = 0 then 6 else 17 | 16 => if b = 0 then 1 else 3 | _ => if b = 0 then 1 else 2
  pay _ _ := 1
  finish _ := 0
  label u := (label u).val

def vertex (x : Nat) := label (last reader reader.root x)
def pairs : List (State × Fin 18) := [(0, 1), (1, 2), (1, 3), (2, 4), (0, 5), (2, 6), (0, 7), (0, 8), (1, 9), (0, 10), (0, 11), (1, 12), (1, 13), (0, 14), (1, 15), (0, 16), (0, 17)]
def tree : Index 18 := (.node (.node (.node (.node (.node (.node (.node .nil (⟨0, 1, 0, false⟩, -1) .nil) (⟨0, 1, 0, true⟩, -1) (.node .nil (⟨0, 1, 1, false⟩, -1) .nil)) (⟨0, 1, 2, true⟩, -3) (.node (.node .nil (⟨0, 1, 3, true⟩, -3) .nil) (⟨0, 1, 5, false⟩, -1) .nil)) (⟨0, 1, 5, true⟩, -1) (.node (.node (.node .nil (⟨0, 1, 7, false⟩, -1) .nil) (⟨0, 1, 7, true⟩, -1) (.node .nil (⟨0, 1, 8, true⟩, -3) .nil)) (⟨0, 1, 9, true⟩, -3) (.node (.node .nil (⟨0, 1, 10, false⟩, -1) .nil) (⟨0, 1, 11, true⟩, -3) .nil))) (⟨0, 1, 12, true⟩, -3) (.node (.node (.node (.node .nil (⟨0, 1, 13, true⟩, -3) .nil) (⟨0, 1, 14, false⟩, -1) (.node .nil (⟨0, 1, 15, true⟩, -3) .nil)) (⟨0, 1, 16, false⟩, -1) (.node (.node .nil (⟨0, 1, 16, true⟩, -1) .nil) (⟨0, 1, 17, false⟩, -1) .nil)) (⟨0, 1, 17, true⟩, -1) (.node (.node (.node .nil (⟨0, 5, 0, true⟩, -2) .nil) (⟨0, 5, 1, false⟩, -1) (.node .nil (⟨0, 5, 8, true⟩, -2) .nil)) (⟨0, 5, 11, true⟩, -2) (.node (.node .nil (⟨0, 5, 16, true⟩, -2) .nil) (⟨0, 5, 17, true⟩, -2) .nil)))) (⟨0, 7, 2, true⟩, -2) (.node (.node (.node (.node (.node .nil (⟨0, 7, 3, true⟩, -2) .nil) (⟨0, 7, 4, false⟩, -1) (.node .nil (⟨0, 7, 6, false⟩, -1) .nil)) (⟨0, 7, 9, true⟩, -2) (.node (.node .nil (⟨0, 7, 12, true⟩, -2) .nil) (⟨0, 8, 2, true⟩, -2) .nil)) (⟨0, 8, 3, true⟩, -2) (.node (.node (.node .nil (⟨0, 8, 4, false⟩, -1) .nil) (⟨0, 8, 6, false⟩, -1) (.node .nil (⟨0, 8, 13, true⟩, -2) .nil)) (⟨0, 8, 15, true⟩, -2) (.node (.node .nil (⟨0, 10, 9, false⟩, -1) .nil) (⟨0, 10, 9, true⟩, -1) .nil))) (⟨0, 10, 12, false⟩, -1) (.node (.node (.node (.node .nil (⟨0, 10, 12, true⟩, -1) .nil) (⟨0, 10, 13, false⟩, -1) (.node .nil (⟨0, 10, 13, true⟩, -1) .nil)) (⟨0, 10, 15, false⟩, -1) (.node (.node .nil (⟨0, 10, 15, true⟩, -1) .nil) (⟨0, 11, 1, false⟩, -1) .nil)) (⟨0, 11, 5, true⟩, -2) (.node (.node (.node .nil (⟨0, 11, 7, true⟩, -2) .nil) (⟨0, 11, 8, true⟩, -2) .nil) (⟨0, 11, 11, true⟩, -2) (.node (.node .nil (⟨0, 14, 4, false⟩, -1) .nil) (⟨0, 14, 6, false⟩, -1) .nil))))) (⟨0, 14, 9, true⟩, -2) (.node (.node (.node (.node (.node (.node .nil (⟨0, 14, 12, true⟩, -2) .nil) (⟨0, 14, 13, true⟩, -2) (.node .nil (⟨0, 14, 15, true⟩, -2) .nil)) (⟨0, 16, 1, false⟩, -1) (.node (.node .nil (⟨0, 16, 8, true⟩, -2) .nil) (⟨0, 16, 11, true⟩, -2) .nil)) (⟨0, 17, 3, true⟩, -2) (.node (.node (.node .nil (⟨0, 17, 6, false⟩, -1) .nil) (⟨1, 2, 0, false⟩, -1) (.node .nil (⟨1, 2, 0, true⟩, -1) .nil)) (⟨1, 2, 8, false⟩, -1) (.node (.node .nil (⟨1, 2, 8, true⟩, -1) .nil) (⟨1, 2, 11, false⟩, -1) .nil))) (⟨1, 2, 11, true⟩, -1) (.node (.node (.node (.node .nil (⟨1, 2, 16, false⟩, -1) .nil) (⟨1, 2, 16, true⟩, -1) (.node .nil (⟨1, 2, 17, false⟩, -1) .nil)) (⟨1, 2, 17, true⟩, -1) (.node (.node .nil (⟨1, 3, 2, false⟩, -1) .nil) (⟨1, 3, 2, true⟩, -1) .nil)) (⟨1, 3, 3, false⟩, -1) (.node (.node (.node .nil (⟨1, 3, 3, true⟩, -1) .nil) (⟨1, 3, 9, false⟩, -1) (.node .nil (⟨1, 3, 9, true⟩, -1) .nil)) (⟨1, 3, 12, false⟩, -1) (.node (.node .nil (⟨1, 3, 12, true⟩, -1) .nil) (⟨1, 9, 3, false⟩, -1) .nil)))) (⟨1, 9, 3, true⟩, -1) (.node (.node (.node (.node (.node .nil (⟨1, 12, 8, false⟩, -1) .nil) (⟨1, 12, 8, true⟩, -1) (.node .nil (⟨1, 12, 11, false⟩, -1) .nil)) (⟨1, 12, 11, true⟩, -1) (.node (.node .nil (⟨1, 13, 8, false⟩, -1) .nil) (⟨1, 13, 8, true⟩, -1) .nil)) (⟨1, 13, 11, false⟩, -1) (.node (.node (.node .nil (⟨1, 13, 11, true⟩, -1) .nil) (⟨1, 15, 3, false⟩, -1) (.node .nil (⟨1, 15, 3, true⟩, -1) .nil)) (⟨2, 4, 2, false⟩, -1) (.node (.node .nil (⟨2, 4, 2, true⟩, -1) .nil) (⟨2, 4, 3, false⟩, -1) .nil))) (⟨2, 4, 3, true⟩, -1) (.node (.node (.node (.node .nil (⟨2, 4, 13, false⟩, -1) .nil) (⟨2, 4, 13, true⟩, -1) (.node .nil (⟨2, 4, 15, false⟩, -1) .nil)) (⟨2, 4, 15, true⟩, -1) (.node (.node .nil (⟨2, 6, 5, false⟩, -1) .nil) (⟨2, 6, 5, true⟩, -1) .nil)) (⟨2, 6, 7, false⟩, -1) (.node (.node (.node .nil (⟨2, 6, 7, true⟩, -1) .nil) (⟨2, 6, 8, false⟩, -1) .nil) (⟨2, 6, 8, true⟩, -1) (.node (.node .nil (⟨2, 6, 11, false⟩, -1) .nil) (⟨2, 6, 11, true⟩, -1) .nil))))))
def potential (_i : Fin 6) : Int := match _i.val with | 0 => 0 | 1 => 9 | 2 => 0 | 3 => 0 | 4 => 6 | _ => 3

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


theorem excludes0 (x t : Nat) : trace 1494 x t ≠ [1, 1, 1, 1] :=
  tracks.excludes (by decide +kernel) x t
#print axioms excludes0

#print axioms bound
#print axioms realized
end Test1494
