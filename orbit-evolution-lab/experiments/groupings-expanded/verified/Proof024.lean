import OELGroupingMoves
import OELCoverageIndex
open SmallMachineSlow
open SmallMachineRegular (width)
open OELCoverage (Reader last Index Indexed)
open OELGrouping

namespace Test1494

def witness (_i _j : Fin 12) : Option Nat :=
  match _i.val with | 0 => (match _j.val with | 0 => some 0 | 1 => none | 2 => none | 3 => none | 4 => none | 5 => none | 6 => none | 7 => none | 8 => none | 9 => none | 10 => none | _ => none) | 1 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => some 1 | 4 => none | 5 => none | 6 => none | 7 => none | 8 => none | 9 => none | 10 => none | _ => none) | 2 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => some 2 | 5 => none | 6 => none | 7 => none | 8 => none | 9 => none | 10 => none | _ => none) | 3 => (match _j.val with | 0 => some 3 | 1 => none | 2 => none | 3 => none | 4 => none | 5 => none | 6 => none | 7 => none | 8 => none | 9 => none | 10 => none | _ => none) | 4 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => none | 5 => none | 6 => none | 7 => none | 8 => some 4 | 9 => none | 10 => some 8 | _ => none) | 5 => (match _j.val with | 0 => none | 1 => some 6 | 2 => none | 3 => none | 4 => none | 5 => none | 6 => none | 7 => none | 8 => some 46 | 9 => none | 10 => some 82 | _ => none) | 6 => (match _j.val with | 0 => none | 1 => none | 2 => some 12 | 3 => none | 4 => some 24 | 5 => none | 6 => none | 7 => none | 8 => none | 9 => none | 10 => none | _ => none) | 7 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => some 10 | 4 => none | 5 => none | 6 => none | 7 => none | 8 => none | 9 => none | 10 => none | _ => none) | 8 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => none | 5 => none | 6 => none | 7 => none | 8 => none | 9 => some 14 | 10 => none | _ => some 18) | 9 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => none | 5 => some 20 | 6 => some 40 | 7 => none | 8 => none | 9 => none | 10 => none | _ => none) | 10 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => none | 5 => none | 6 => some 28 | 7 => none | 8 => none | 9 => none | 10 => none | _ => none) | _ => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => none | 5 => none | 6 => none | 7 => some 60 | 8 => none | 9 => some 120 | 10 => none | _ => some 200)

def graph : Graph 12 where
  move _i := match _i.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => -2 | 4 => 1 | 5 => -2 | 6 => -2 | 7 => -2 | 8 => 1 | 9 => -2 | 10 => 1 | _ => -2
  edge i j := (witness i j).isSome

def label (_i : Fin 26) : Fin 12 := match _i.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 2 | 5 => 0 | 6 => 3 | 7 => 4 | 8 => 0 | 9 => 5 | 10 => 0 | 11 => 6 | 12 => 0 | 13 => 7 | 14 => 8 | 15 => 0 | 16 => 9 | 17 => 0 | 18 => 10 | 19 => 0 | 20 => 0 | 21 => 0 | 22 => 2 | 23 => 0 | 24 => 11 | _ => 0
def reader : Reader 26 where
  root := 0
  step _i b := match _i.val with | 0 => if b = 0 then 1 else 2 | 1 => if b = 0 then 3 else 4 | 2 => if b = 0 then 5 else 6 | 3 => if b = 0 then 3 else 7 | 4 => if b = 0 then 8 else 9 | 5 => if b = 0 then 3 else 9 | 6 => if b = 0 then 3 else 7 | 7 => if b = 0 then 10 else 11 | 8 => if b = 0 then 12 else 13 | 9 => if b = 0 then 3 else 14 | 10 => if b = 0 then 15 else 16 | 11 => if b = 0 then 17 else 18 | 12 => if b = 0 then 19 else 14 | 13 => if b = 0 then 3 else 7 | 14 => if b = 0 then 5 else 16 | 15 => if b = 0 then 20 else 18 | 16 => if b = 0 then 3 else 7 | 17 => if b = 0 then 21 else 22 | 18 => if b = 0 then 23 else 24 | 19 => if b = 0 then 17 else 18 | 20 => if b = 0 then 3 else 14 | 21 => if b = 0 then 3 else 22 | 22 => if b = 0 then 25 else 9 | 23 => if b = 0 then 21 else 11 | 24 => if b = 0 then 3 else 7 | _ => if b = 0 then 12 else 24
  pay _ _ := 1
  finish _ := 0
  label u := (label u).val

def vertex (x : Nat) := label (last reader reader.root x)
def pairs : List (State × Fin 26) := [(0, 1), (1, 2), (0, 3), (1, 4), (2, 5), (0, 6), (1, 7), (2, 8), (0, 9), (2, 10), (0, 11), (0, 12), (0, 13), (1, 14), (0, 15), (0, 16), (0, 17), (1, 18), (0, 19), (0, 20), (0, 21), (1, 22), (2, 23), (0, 24), (2, 25)]
def tree : Index 26 := (.node (.node (.node (.node (.node (.node (.node .nil (⟨0, 1, 0, false⟩, -1) .nil) (⟨0, 1, 0, true⟩, -1) (.node .nil (⟨0, 3, 0, true⟩, -2) .nil)) (⟨0, 3, 1, false⟩, -1) (.node (.node .nil (⟨0, 3, 2, true⟩, -3) .nil) (⟨0, 3, 3, false⟩, -1) .nil)) (⟨0, 3, 4, true⟩, -5) (.node (.node (.node .nil (⟨0, 3, 6, false⟩, -1) .nil) (⟨0, 3, 6, true⟩, -1) (.node .nil (⟨0, 3, 7, true⟩, -5) .nil)) (⟨0, 3, 9, true⟩, -3) (.node (.node .nil (⟨0, 3, 11, true⟩, -2) .nil) (⟨0, 3, 13, true⟩, -3) .nil))) (⟨0, 3, 14, true⟩, -3) (.node (.node (.node (.node .nil (⟨0, 3, 16, false⟩, -1) .nil) (⟨0, 3, 16, true⟩, -1) (.node .nil (⟨0, 3, 17, false⟩, -1) .nil)) (⟨0, 3, 18, true⟩, -3) (.node (.node .nil (⟨0, 3, 21, false⟩, -1) .nil) (⟨0, 3, 22, true⟩, -5) .nil)) (⟨0, 3, 24, false⟩, -1) (.node (.node (.node .nil (⟨0, 3, 24, true⟩, -1) .nil) (⟨0, 6, 0, true⟩, -2) (.node .nil (⟨0, 6, 1, false⟩, -1) .nil)) (⟨0, 9, 2, true⟩, -2) (.node (.node .nil (⟨0, 9, 5, false⟩, -1) .nil) (⟨0, 9, 14, true⟩, -2) .nil)))) (⟨0, 9, 18, true⟩, -2) (.node (.node (.node (.node (.node .nil (⟨0, 9, 23, false⟩, -1) .nil) (⟨0, 11, 4, true⟩, -2) (.node .nil (⟨0, 11, 7, true⟩, -2) .nil)) (⟨0, 11, 8, false⟩, -1) (.node (.node .nil (⟨0, 11, 10, false⟩, -1) .nil) (⟨0, 11, 22, true⟩, -2) .nil)) (⟨0, 11, 25, false⟩, -1) (.node (.node (.node .nil (⟨0, 12, 7, false⟩, -1) .nil) (⟨0, 12, 7, true⟩, -1) (.node .nil (⟨0, 13, 3, false⟩, -1) .nil)) (⟨0, 13, 6, true⟩, -2) (.node (.node .nil (⟨0, 15, 14, false⟩, -1) .nil) (⟨0, 15, 14, true⟩, -1) .nil))) (⟨0, 15, 18, false⟩, -1) (.node (.node (.node (.node .nil (⟨0, 15, 18, true⟩, -1) .nil) (⟨0, 16, 3, false⟩, -1) (.node .nil (⟨0, 16, 9, true⟩, -2) .nil)) (⟨0, 16, 11, true⟩, -2) (.node (.node .nil (⟨0, 16, 17, false⟩, -1) .nil) (⟨0, 17, 4, true⟩, -3) .nil)) (⟨0, 17, 7, true⟩, -3) (.node (.node (.node .nil (⟨0, 17, 12, false⟩, -1) .nil) (⟨0, 17, 15, false⟩, -1) (.node .nil (⟨0, 17, 22, true⟩, -3) .nil)) (⟨0, 19, 7, true⟩, -2) (.node (.node .nil (⟨0, 19, 10, false⟩, -1) .nil) (⟨0, 20, 5, false⟩, -1) .nil))))) (⟨0, 20, 14, true⟩, -2) (.node (.node (.node (.node (.node (.node .nil (⟨0, 20, 18, true⟩, -2) .nil) (⟨0, 20, 23, false⟩, -1) (.node .nil (⟨0, 21, 4, true⟩, -4) .nil)) (⟨0, 21, 7, true⟩, -4) (.node (.node .nil (⟨0, 21, 11, false⟩, -1) .nil) (⟨0, 21, 11, true⟩, -1) .nil)) (⟨0, 21, 19, false⟩, -1) (.node (.node (.node .nil (⟨0, 21, 20, false⟩, -1) .nil) (⟨0, 21, 22, true⟩, -4) (.node .nil (⟨0, 24, 3, false⟩, -1) .nil)) (⟨0, 24, 13, true⟩, -2) (.node (.node .nil (⟨0, 24, 16, true⟩, -2) .nil) (⟨0, 24, 24, true⟩, -2) .nil))) (⟨1, 2, 0, false⟩, -1) (.node (.node (.node (.node .nil (⟨1, 2, 0, true⟩, -1) .nil) (⟨1, 4, 2, false⟩, -1) (.node .nil (⟨1, 4, 2, true⟩, -1) .nil)) (⟨1, 7, 4, false⟩, -1) (.node (.node .nil (⟨1, 7, 4, true⟩, -1) .nil) (⟨1, 7, 7, false⟩, -1) .nil)) (⟨1, 7, 7, true⟩, -1) (.node (.node (.node .nil (⟨1, 7, 22, false⟩, -1) .nil) (⟨1, 7, 22, true⟩, -1) (.node .nil (⟨1, 14, 9, false⟩, -1) .nil)) (⟨1, 14, 9, true⟩, -1) (.node (.node .nil (⟨1, 14, 11, false⟩, -1) .nil) (⟨1, 14, 11, true⟩, -1) .nil)))) (⟨1, 18, 13, false⟩, -1) (.node (.node (.node (.node (.node .nil (⟨1, 18, 13, true⟩, -1) .nil) (⟨1, 18, 16, false⟩, -1) (.node .nil (⟨1, 18, 16, true⟩, -1) .nil)) (⟨1, 18, 24, false⟩, -1) (.node (.node .nil (⟨1, 18, 24, true⟩, -1) .nil) (⟨1, 22, 14, false⟩, -1) .nil)) (⟨1, 22, 14, true⟩, -1) (.node (.node (.node .nil (⟨1, 22, 18, false⟩, -1) .nil) (⟨1, 22, 18, true⟩, -1) (.node .nil (⟨2, 5, 2, false⟩, -1) .nil)) (⟨2, 5, 2, true⟩, -1) (.node (.node .nil (⟨2, 5, 14, false⟩, -1) .nil) (⟨2, 5, 14, true⟩, -1) .nil))) (⟨2, 5, 18, false⟩, -1) (.node (.node (.node (.node .nil (⟨2, 5, 18, true⟩, -1) .nil) (⟨2, 8, 6, false⟩, -1) (.node .nil (⟨2, 8, 6, true⟩, -1) .nil)) (⟨2, 10, 9, false⟩, -1) (.node (.node .nil (⟨2, 10, 9, true⟩, -1) .nil) (⟨2, 10, 11, false⟩, -1) .nil)) (⟨2, 10, 11, true⟩, -1) (.node (.node (.node .nil (⟨2, 23, 7, false⟩, -1) .nil) (⟨2, 23, 7, true⟩, -1) (.node .nil (⟨2, 25, 16, false⟩, -1) .nil)) (⟨2, 25, 16, true⟩, -1) (.node (.node .nil (⟨2, 25, 24, false⟩, -1) .nil) (⟨2, 25, 24, true⟩, -1) .nil))))))
def potential (_i : Fin 12) : Int := match _i.val with | 0 => 0 | 1 => 3 | 2 => 9 | 3 => 0 | 4 => 6 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 3 | 9 => 0 | 10 => 3 | _ => 0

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


#print axioms bound
#print axioms realized
end Test1494
