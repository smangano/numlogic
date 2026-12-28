import OELGroupingMoves
import OELCoverageIndex
open SmallMachineSlow
open SmallMachineRegular (width)
open OELCoverage (Reader last Index Indexed)
open OELGrouping

namespace Test1494

def witness (_i _j : Fin 13) : Option Nat :=
  match _i.val with | 0 => (match _j.val with | 0 => some 0 | 1 => none | 2 => none | 3 => none | 4 => none | 5 => none | 6 => none | 7 => none | 8 => none | 9 => none | 10 => none | 11 => none | _ => none) | 1 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => some 1 | 4 => none | 5 => none | 6 => none | 7 => some 28 | 8 => none | 9 => none | 10 => none | 11 => some 14 | _ => none) | 2 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => some 2 | 5 => none | 6 => none | 7 => none | 8 => none | 9 => none | 10 => none | 11 => none | _ => none) | 3 => (match _j.val with | 0 => some 3 | 1 => none | 2 => none | 3 => some 100 | 4 => none | 5 => none | 6 => some 30 | 7 => none | 8 => some 60 | 9 => none | 10 => none | 11 => none | _ => none) | 4 => (match _j.val with | 0 => none | 1 => some 4 | 2 => none | 3 => none | 4 => none | 5 => none | 6 => none | 7 => none | 8 => none | 9 => none | 10 => none | 11 => none | _ => none) | 5 => (match _j.val with | 0 => none | 1 => some 6 | 2 => none | 3 => none | 4 => none | 5 => none | 6 => none | 7 => none | 8 => none | 9 => none | 10 => none | 11 => none | _ => none) | 6 => (match _j.val with | 0 => none | 1 => some 5 | 2 => none | 3 => none | 4 => some 164 | 5 => none | 6 => none | 7 => none | 8 => none | 9 => some 92 | 10 => some 46 | 11 => none | _ => none) | 7 => (match _j.val with | 0 => none | 1 => none | 2 => some 12 | 3 => none | 4 => some 24 | 5 => none | 6 => none | 7 => none | 8 => none | 9 => some 54 | 10 => none | 11 => none | _ => none) | 8 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => some 10 | 4 => none | 5 => some 20 | 6 => none | 7 => some 40 | 8 => none | 9 => none | 10 => none | 11 => none | _ => some 172) | 9 => (match _j.val with | 0 => none | 1 => some 9 | 2 => none | 3 => none | 4 => none | 5 => none | 6 => none | 7 => none | 8 => none | 9 => none | 10 => none | 11 => none | _ => none) | 10 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => none | 5 => none | 6 => none | 7 => some 220 | 8 => none | 9 => none | 10 => none | 11 => some 13 | _ => none) | 11 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => none | 5 => none | 6 => some 29 | 7 => none | 8 => some 476 | 9 => none | 10 => none | 11 => none | _ => none) | _ => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => none | 5 => none | 6 => none | 7 => some 50 | 8 => none | 9 => none | 10 => none | 11 => none | _ => none)

def graph : Graph 13 where
  move _i := match _i.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => -2 | 4 => 1 | 5 => -2 | 6 => -2 | 7 => -2 | 8 => -2 | 9 => 1 | 10 => 1 | 11 => -2 | _ => -2
  edge i j := (witness i j).isSome

def label (_i : Fin 29) : Fin 13 := match _i.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 2 | 5 => 0 | 6 => 3 | 7 => 4 | 8 => 0 | 9 => 5 | 10 => 0 | 11 => 6 | 12 => 0 | 13 => 7 | 14 => 0 | 15 => 8 | 16 => 9 | 17 => 10 | 18 => 0 | 19 => 0 | 20 => 1 | 21 => 0 | 22 => 1 | 23 => 11 | 24 => 0 | 25 => 0 | 26 => 12 | 27 => 6 | _ => 10
def reader : Reader 29 where
  root := 0
  step _i b := match _i.val with | 0 => if b = 0 then 1 else 2 | 1 => if b = 0 then 3 else 4 | 2 => if b = 0 then 5 else 6 | 3 => if b = 0 then 3 else 7 | 4 => if b = 0 then 8 else 9 | 5 => if b = 0 then 10 else 11 | 6 => if b = 0 then 3 else 7 | 7 => if b = 0 then 12 else 13 | 8 => if b = 0 then 14 else 15 | 9 => if b = 0 then 3 else 2 | 10 => if b = 0 then 3 else 16 | 11 => if b = 0 then 3 else 17 | 12 => if b = 0 then 18 else 15 | 13 => if b = 0 then 19 else 20 | 14 => if b = 0 then 21 else 22 | 15 => if b = 0 then 3 else 16 | 16 => if b = 0 then 12 else 13 | 17 => if b = 0 then 5 else 23 | 18 => if b = 0 then 24 else 20 | 19 => if b = 0 then 1 else 4 | 20 => if b = 0 then 25 else 6 | 21 => if b = 0 then 19 else 20 | 22 => if b = 0 then 5 else 26 | 23 => if b = 0 then 3 else 16 | 24 => if b = 0 then 3 else 2 | 25 => if b = 0 then 1 else 27 | 26 => if b = 0 then 3 else 7 | 27 => if b = 0 then 19 else 28 | _ => if b = 0 then 25 else 23
  pay _ _ := 1
  finish _ := 0
  label u := (label u).val

def vertex (x : Nat) := label (last reader reader.root x)
def pairs : List (State × Fin 29) := [(0, 1), (1, 2), (0, 3), (1, 4), (2, 5), (0, 6), (1, 7), (2, 8), (0, 9), (0, 10), (0, 11), (2, 12), (0, 13), (0, 14), (0, 15), (1, 16), (1, 17), (0, 18), (0, 19), (1, 20), (0, 21), (1, 22), (0, 23), (0, 24), (2, 25), (0, 26), (0, 27), (1, 28)]
def tree : Index 29 := (.node (.node (.node (.node (.node (.node (.node (.node .nil (⟨0, 1, 0, false⟩, -1) .nil) (⟨0, 1, 0, true⟩, -1) .nil) (⟨0, 1, 4, true⟩, -4) (.node .nil (⟨0, 1, 7, true⟩, -4) .nil)) (⟨0, 1, 13, false⟩, -1) (.node (.node (.node .nil (⟨0, 1, 13, true⟩, -1) .nil) (⟨0, 1, 16, true⟩, -4) .nil) (⟨0, 1, 21, false⟩, -1) (.node .nil (⟨0, 1, 24, false⟩, -1) .nil))) (⟨0, 3, 0, true⟩, -2) (.node (.node (.node (.node .nil (⟨0, 3, 1, false⟩, -1) .nil) (⟨0, 3, 2, true⟩, -3) .nil) (⟨0, 3, 3, false⟩, -1) (.node .nil (⟨0, 3, 4, true⟩, -5) .nil)) (⟨0, 3, 6, true⟩, -2) (.node (.node .nil (⟨0, 3, 7, true⟩, -5) .nil) (⟨0, 3, 9, true⟩, -3) (.node .nil (⟨0, 3, 10, false⟩, -1) .nil)))) (⟨0, 3, 11, true⟩, -3) (.node (.node (.node (.node (.node .nil (⟨0, 3, 13, true⟩, -2) .nil) (⟨0, 3, 15, true⟩, -3) .nil) (⟨0, 3, 16, true⟩, -5) (.node .nil (⟨0, 3, 17, true⟩, -3) .nil)) (⟨0, 3, 19, false⟩, -1) (.node (.node .nil (⟨0, 3, 20, true⟩, -3) .nil) (⟨0, 3, 22, true⟩, -3) (.node .nil (⟨0, 3, 23, true⟩, -2) .nil))) (⟨0, 3, 26, true⟩, -3) (.node (.node (.node (.node .nil (⟨0, 3, 27, true⟩, -3) .nil) (⟨0, 3, 28, true⟩, -3) .nil) (⟨0, 6, 0, true⟩, -2) (.node .nil (⟨0, 6, 1, false⟩, -1) .nil)) (⟨0, 6, 3, false⟩, -1) (.node (.node .nil (⟨0, 6, 6, true⟩, -2) .nil) (⟨0, 6, 11, true⟩, -2) (.node .nil (⟨0, 6, 15, true⟩, -2) .nil))))) (⟨0, 6, 19, false⟩, -1) (.node (.node (.node (.node (.node (.node .nil (⟨0, 6, 27, true⟩, -2) .nil) (⟨0, 9, 2, true⟩, -2) .nil) (⟨0, 9, 5, false⟩, -1) (.node .nil (⟨0, 9, 20, true⟩, -2) .nil)) (⟨0, 9, 22, true⟩, -2) (.node (.node (.node .nil (⟨0, 9, 25, false⟩, -1) .nil) (⟨0, 10, 6, false⟩, -1) .nil) (⟨0, 10, 6, true⟩, -1) (.node .nil (⟨0, 10, 23, false⟩, -1) .nil))) (⟨0, 10, 23, true⟩, -1) (.node (.node (.node (.node .nil (⟨0, 11, 2, true⟩, -2) .nil) (⟨0, 11, 5, false⟩, -1) .nil) (⟨0, 11, 17, true⟩, -2) (.node .nil (⟨0, 11, 20, true⟩, -2) .nil)) (⟨0, 11, 25, false⟩, -1) (.node (.node .nil (⟨0, 11, 28, true⟩, -2) .nil) (⟨0, 13, 4, true⟩, -2) (.node .nil (⟨0, 13, 7, true⟩, -2) .nil)))) (⟨0, 13, 8, false⟩, -1) (.node (.node (.node (.node (.node .nil (⟨0, 13, 12, false⟩, -1) .nil) (⟨0, 13, 16, true⟩, -2) .nil) (⟨0, 14, 7, false⟩, -1) (.node .nil (⟨0, 14, 7, true⟩, -1) .nil)) (⟨0, 15, 3, false⟩, -1) (.node (.node .nil (⟨0, 15, 6, true⟩, -2) .nil) (⟨0, 15, 9, true⟩, -2) (.node .nil (⟨0, 15, 13, true⟩, -2) .nil))) (⟨0, 15, 19, false⟩, -1) (.node (.node (.node (.node .nil (⟨0, 15, 26, true⟩, -2) .nil) (⟨0, 18, 2, false⟩, -1) .nil) (⟨0, 18, 2, true⟩, -1) (.node .nil (⟨0, 18, 20, false⟩, -1) .nil)) (⟨0, 18, 20, true⟩, -1) (.node (.node .nil (⟨0, 19, 4, true⟩, -3) .nil) (⟨0, 19, 7, true⟩, -3) (.node .nil (⟨0, 19, 14, false⟩, -1) .nil)))))) (⟨0, 19, 16, true⟩, -3) (.node (.node (.node (.node (.node (.node (.node .nil (⟨0, 19, 18, false⟩, -1) .nil) (⟨0, 21, 7, true⟩, -2) .nil) (⟨0, 21, 12, false⟩, -1) (.node .nil (⟨0, 23, 3, false⟩, -1) .nil)) (⟨0, 23, 11, true⟩, -2) (.node (.node (.node .nil (⟨0, 23, 15, true⟩, -2) .nil) (⟨0, 23, 19, false⟩, -1) .nil) (⟨0, 23, 27, true⟩, -2) (.node .nil (⟨0, 24, 2, true⟩, -2) .nil))) (⟨0, 24, 5, false⟩, -1) (.node (.node (.node (.node .nil (⟨0, 24, 20, true⟩, -2) .nil) (⟨0, 24, 25, false⟩, -1) .nil) (⟨0, 26, 13, true⟩, -2) (.node .nil (⟨0, 26, 19, false⟩, -1) .nil)) (⟨0, 27, 7, true⟩, -2) (.node (.node .nil (⟨0, 27, 12, false⟩, -1) .nil) (⟨0, 27, 16, true⟩, -2) (.node .nil (⟨1, 2, 0, false⟩, -1) .nil)))) (⟨1, 2, 0, true⟩, -1) (.node (.node (.node (.node (.node .nil (⟨1, 2, 11, false⟩, -1) .nil) (⟨1, 2, 11, true⟩, -1) .nil) (⟨1, 2, 27, false⟩, -1) (.node .nil (⟨1, 2, 27, true⟩, -1) .nil)) (⟨1, 4, 2, false⟩, -1) (.node (.node .nil (⟨1, 4, 2, true⟩, -1) .nil) (⟨1, 4, 20, false⟩, -1) (.node .nil (⟨1, 4, 20, true⟩, -1) .nil))) (⟨1, 4, 22, false⟩, -1) (.node (.node (.node (.node .nil (⟨1, 4, 22, true⟩, -1) .nil) (⟨1, 7, 4, false⟩, -1) .nil) (⟨1, 7, 4, true⟩, -1) (.node .nil (⟨1, 7, 7, false⟩, -1) .nil)) (⟨1, 7, 7, true⟩, -1) (.node (.node .nil (⟨1, 7, 16, false⟩, -1) .nil) (⟨1, 7, 16, true⟩, -1) (.node .nil (⟨1, 16, 4, false⟩, -1) .nil))))) (⟨1, 16, 4, true⟩, -1) (.node (.node (.node (.node (.node (.node .nil (⟨1, 16, 7, false⟩, -1) .nil) (⟨1, 16, 7, true⟩, -1) .nil) (⟨1, 16, 16, false⟩, -1) (.node .nil (⟨1, 16, 16, true⟩, -1) .nil)) (⟨1, 17, 11, false⟩, -1) (.node (.node (.node .nil (⟨1, 17, 11, true⟩, -1) .nil) (⟨1, 17, 27, false⟩, -1) .nil) (⟨1, 17, 27, true⟩, -1) (.node .nil (⟨1, 20, 6, false⟩, -1) .nil))) (⟨1, 20, 6, true⟩, -1) (.node (.node (.node (.node .nil (⟨1, 20, 15, false⟩, -1) .nil) (⟨1, 20, 15, true⟩, -1) .nil) (⟨1, 22, 13, false⟩, -1) (.node .nil (⟨1, 22, 13, true⟩, -1) .nil)) (⟨1, 28, 15, false⟩, -1) (.node (.node .nil (⟨1, 28, 15, true⟩, -1) .nil) (⟨2, 5, 2, false⟩, -1) (.node .nil (⟨2, 5, 2, true⟩, -1) .nil)))) (⟨2, 5, 17, false⟩, -1) (.node (.node (.node (.node (.node .nil (⟨2, 5, 17, true⟩, -1) .nil) (⟨2, 5, 20, false⟩, -1) .nil) (⟨2, 5, 20, true⟩, -1) (.node .nil (⟨2, 5, 28, false⟩, -1) .nil)) (⟨2, 5, 28, true⟩, -1) (.node (.node .nil (⟨2, 8, 6, false⟩, -1) .nil) (⟨2, 8, 6, true⟩, -1) (.node .nil (⟨2, 8, 26, false⟩, -1) .nil))) (⟨2, 8, 26, true⟩, -1) (.node (.node (.node (.node .nil (⟨2, 12, 9, false⟩, -1) .nil) (⟨2, 12, 9, true⟩, -1) .nil) (⟨2, 12, 13, false⟩, -1) (.node .nil (⟨2, 12, 13, true⟩, -1) .nil)) (⟨2, 25, 7, false⟩, -1) (.node (.node .nil (⟨2, 25, 7, true⟩, -1) .nil) (⟨2, 25, 16, false⟩, -1) (.node .nil (⟨2, 25, 16, true⟩, -1) .nil)))))))
def potential (_i : Fin 13) : Int := match _i.val with | 0 => 0 | 1 => 3 | 2 => 9 | 3 => 0 | 4 => 6 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 6 | 10 => 3 | 11 => 0 | _ => 0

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

theorem excludes1 (x t : Nat) : trace 1494 x t ≠ [1, 1, 1, 1] :=
  tracks.excludes (by decide +kernel) x t
#print axioms excludes1

#print axioms bound
#print axioms realized
end Test1494
