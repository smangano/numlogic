import OELGroupingMoves
import OELCoverageIndex
open SmallMachineSlow
open SmallMachineRegular (width)
open OELCoverage (Reader last Index Indexed)
open OELGrouping

namespace Test1494

def witness (_i _j : Fin 7) : Option Nat :=
  match _i.val with | 0 => (match _j.val with | 0 => some 0 | 1 => none | 2 => none | 3 => none | 4 => none | 5 => none | _ => none) | 1 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => some 1 | 4 => none | 5 => none | _ => none) | 2 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => none | 5 => none | _ => some 2) | 3 => (match _j.val with | 0 => some 3 | 1 => some 6 | 2 => some 12 | 3 => some 20 | 4 => some 24 | 5 => some 30 | _ => some 25) | 4 => (match _j.val with | 0 => none | 1 => some 4 | 2 => none | 3 => some 18 | 4 => none | 5 => none | _ => some 44) | 5 => (match _j.val with | 0 => none | 1 => some 5 | 2 => none | 3 => some 10 | 4 => none | 5 => none | _ => some 92) | _ => (match _j.val with | 0 => none | 1 => some 7 | 2 => none | 3 => none | 4 => none | 5 => none | _ => none)

def graph : Graph 7 where
  move _i := match _i.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => -2 | 4 => 1 | 5 => -2 | _ => 1
  edge i j := (witness i j).isSome

def label (_i : Fin 33) : Fin 7 := match _i.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 2 | 5 => 0 | 6 => 3 | 7 => 4 | 8 => 0 | 9 => 3 | 10 => 5 | 11 => 6 | 12 => 0 | 13 => 3 | 14 => 0 | 15 => 5 | 16 => 0 | 17 => 0 | 18 => 0 | 19 => 0 | 20 => 1 | 21 => 0 | 22 => 4 | 23 => 0 | 24 => 4 | 25 => 0 | 26 => 4 | 27 => 0 | 28 => 0 | 29 => 0 | 30 => 0 | 31 => 5 | _ => 0
def reader : Reader 33 where
  root := 0
  step _i b := match _i.val with | 0 => if b = 0 then 1 else 2 | 1 => if b = 0 then 3 else 4 | 2 => if b = 0 then 5 else 6 | 3 => if b = 0 then 3 else 7 | 4 => if b = 0 then 8 else 9 | 5 => if b = 0 then 3 else 10 | 6 => if b = 0 then 3 else 11 | 7 => if b = 0 then 12 else 13 | 8 => if b = 0 then 14 else 15 | 9 => if b = 0 then 3 else 2 | 10 => if b = 0 then 16 else 2 | 11 => if b = 0 then 17 else 13 | 12 => if b = 0 then 18 else 6 | 13 => if b = 0 then 19 else 20 | 14 => if b = 0 then 21 else 22 | 15 => if b = 0 then 16 else 11 | 16 => if b = 0 then 3 else 11 | 17 => if b = 0 then 18 else 15 | 18 => if b = 0 then 23 else 24 | 19 => if b = 0 then 25 else 26 | 20 => if b = 0 then 27 else 6 | 21 => if b = 0 then 19 else 24 | 22 => if b = 0 then 28 else 6 | 23 => if b = 0 then 3 else 22 | 24 => if b = 0 then 29 else 6 | 25 => if b = 0 then 3 else 26 | 26 => if b = 0 then 30 else 9 | 27 => if b = 0 then 25 else 31 | 28 => if b = 0 then 3 else 9 | 29 => if b = 0 then 25 else 13 | 30 => if b = 0 then 14 else 6 | 31 => if b = 0 then 32 else 20 | _ => if b = 0 then 25 else 4
  pay _ _ := 1
  finish _ := 0
  label u := (label u).val

def vertex (x : Nat) := label (last reader reader.root x)
def pairs : List (State × Fin 33) := [(0, 1), (1, 2), (0, 3), (1, 4), (2, 5), (0, 6), (1, 7), (2, 8), (0, 9), (0, 10), (1, 11), (2, 12), (0, 13), (0, 14), (0, 15), (0, 16), (2, 17), (0, 18), (0, 19), (1, 20), (0, 21), (1, 22), (0, 23), (1, 24), (0, 25), (1, 26), (2, 27), (2, 28), (2, 29), (2, 30), (0, 31), (0, 32)]
def tree : Index 33 := (.node (.node (.node (.node (.node (.node (.node (.node .nil (⟨0, 1, 0, false⟩, -1) .nil) (⟨0, 1, 0, true⟩, -1) .nil) (⟨0, 3, 0, true⟩, -2) (.node (.node .nil (⟨0, 3, 1, false⟩, -1) .nil) (⟨0, 3, 2, true⟩, -3) .nil)) (⟨0, 3, 3, false⟩, -1) (.node (.node (.node .nil (⟨0, 3, 4, true⟩, -5) .nil) (⟨0, 3, 6, false⟩, -1) .nil) (⟨0, 3, 6, true⟩, -1) (.node .nil (⟨0, 3, 7, true⟩, -5) .nil))) (⟨0, 3, 9, true⟩, -3) (.node (.node (.node (.node .nil (⟨0, 3, 10, true⟩, -3) .nil) (⟨0, 3, 11, true⟩, -5) .nil) (⟨0, 3, 13, true⟩, -2) (.node (.node .nil (⟨0, 3, 15, true⟩, -3) .nil) (⟨0, 3, 19, false⟩, -1) .nil)) (⟨0, 3, 20, true⟩, -3) (.node (.node (.node .nil (⟨0, 3, 22, true⟩, -3) .nil) (⟨0, 3, 24, true⟩, -3) .nil) (⟨0, 3, 25, false⟩, -1) (.node .nil (⟨0, 3, 26, true⟩, -5) .nil)))) (⟨0, 3, 31, true⟩, -3) (.node (.node (.node (.node (.node .nil (⟨0, 6, 0, true⟩, -2) .nil) (⟨0, 6, 1, false⟩, -1) .nil) (⟨0, 6, 3, false⟩, -1) (.node (.node .nil (⟨0, 6, 6, true⟩, -2) .nil) (⟨0, 6, 9, true⟩, -2) .nil)) (⟨0, 6, 10, true⟩, -2) (.node (.node (.node .nil (⟨0, 6, 13, true⟩, -2) .nil) (⟨0, 6, 15, true⟩, -2) .nil) (⟨0, 6, 16, false⟩, -1) (.node .nil (⟨0, 6, 19, false⟩, -1) .nil))) (⟨0, 6, 31, true⟩, -2) (.node (.node (.node (.node .nil (⟨0, 6, 32, false⟩, -1) .nil) (⟨0, 9, 2, true⟩, -2) .nil) (⟨0, 9, 5, false⟩, -1) (.node .nil (⟨0, 9, 20, true⟩, -2) .nil)) (⟨0, 9, 22, true⟩, -2) (.node (.node (.node .nil (⟨0, 9, 24, true⟩, -2) .nil) (⟨0, 9, 27, false⟩, -1) .nil) (⟨0, 9, 28, false⟩, -1) (.node .nil (⟨0, 9, 29, false⟩, -1) .nil))))) (⟨0, 10, 2, true⟩, -2) (.node (.node (.node (.node (.node (.node .nil (⟨0, 10, 5, false⟩, -1) .nil) (⟨0, 10, 20, true⟩, -2) .nil) (⟨0, 10, 27, false⟩, -1) (.node (.node .nil (⟨0, 13, 4, true⟩, -2) .nil) (⟨0, 13, 7, true⟩, -2) .nil)) (⟨0, 13, 8, false⟩, -1) (.node (.node (.node .nil (⟨0, 13, 11, true⟩, -2) .nil) (⟨0, 13, 12, false⟩, -1) .nil) (⟨0, 13, 17, false⟩, -1) (.node .nil (⟨0, 13, 26, true⟩, -2) .nil))) (⟨0, 13, 30, false⟩, -1) (.node (.node (.node (.node .nil (⟨0, 14, 11, false⟩, -1) .nil) (⟨0, 14, 11, true⟩, -1) .nil) (⟨0, 15, 3, false⟩, -1) (.node (.node .nil (⟨0, 15, 6, true⟩, -2) .nil) (⟨0, 15, 9, true⟩, -2) .nil)) (⟨0, 15, 13, true⟩, -2) (.node (.node (.node .nil (⟨0, 15, 19, false⟩, -1) .nil) (⟨0, 16, 2, true⟩, -3) .nil) (⟨0, 16, 3, false⟩, -1) (.node .nil (⟨0, 16, 6, true⟩, -3) .nil)))) (⟨0, 16, 9, true⟩, -3) (.node (.node (.node (.node (.node .nil (⟨0, 16, 13, true⟩, -3) .nil) (⟨0, 16, 20, true⟩, -3) .nil) (⟨0, 16, 25, false⟩, -1) (.node (.node .nil (⟨0, 18, 2, false⟩, -1) .nil) (⟨0, 18, 2, true⟩, -1) .nil)) (⟨0, 18, 20, false⟩, -1) (.node (.node (.node .nil (⟨0, 18, 20, true⟩, -1) .nil) (⟨0, 19, 4, true⟩, -3) .nil) (⟨0, 19, 7, true⟩, -3) (.node .nil (⟨0, 19, 11, true⟩, -3) .nil))) (⟨0, 19, 14, false⟩, -1) (.node (.node (.node (.node .nil (⟨0, 19, 18, false⟩, -1) .nil) (⟨0, 19, 26, true⟩, -3) .nil) (⟨0, 21, 11, true⟩, -2) (.node .nil (⟨0, 21, 17, false⟩, -1) .nil)) (⟨0, 23, 2, true⟩, -2) (.node (.node (.node .nil (⟨0, 23, 5, false⟩, -1) .nil) (⟨0, 23, 20, true⟩, -2) .nil) (⟨0, 23, 27, false⟩, -1) (.node .nil (⟨0, 25, 4, true⟩, -4) .nil)))))) (⟨0, 25, 7, true⟩, -4) (.node (.node (.node (.node (.node (.node (.node .nil (⟨0, 25, 11, true⟩, -4) .nil) (⟨0, 25, 13, false⟩, -1) .nil) (⟨0, 25, 13, true⟩, -1) (.node (.node .nil (⟨0, 25, 21, false⟩, -1) .nil) (⟨0, 25, 23, false⟩, -1) .nil)) (⟨0, 25, 26, true⟩, -4) (.node (.node (.node .nil (⟨0, 31, 11, true⟩, -2) .nil) (⟨0, 31, 17, false⟩, -1) .nil) (⟨0, 32, 11, true⟩, -3) (.node .nil (⟨0, 32, 18, false⟩, -1) .nil))) (⟨1, 2, 0, false⟩, -1) (.node (.node (.node (.node .nil (⟨1, 2, 0, true⟩, -1) .nil) (⟨1, 2, 9, false⟩, -1) .nil) (⟨1, 2, 9, true⟩, -1) (.node (.node .nil (⟨1, 2, 10, false⟩, -1) .nil) (⟨1, 2, 10, true⟩, -1) .nil)) (⟨1, 2, 13, false⟩, -1) (.node (.node (.node .nil (⟨1, 2, 13, true⟩, -1) .nil) (⟨1, 2, 31, false⟩, -1) .nil) (⟨1, 2, 31, true⟩, -1) (.node .nil (⟨1, 4, 2, false⟩, -1) .nil)))) (⟨1, 4, 2, true⟩, -1) (.node (.node (.node (.node (.node .nil (⟨1, 4, 24, false⟩, -1) .nil) (⟨1, 4, 24, true⟩, -1) .nil) (⟨1, 7, 4, false⟩, -1) (.node (.node .nil (⟨1, 7, 4, true⟩, -1) .nil) (⟨1, 7, 7, false⟩, -1) .nil)) (⟨1, 7, 7, true⟩, -1) (.node (.node (.node .nil (⟨1, 7, 11, false⟩, -1) .nil) (⟨1, 7, 11, true⟩, -1) .nil) (⟨1, 7, 26, false⟩, -1) (.node .nil (⟨1, 7, 26, true⟩, -1) .nil))) (⟨1, 11, 4, false⟩, -1) (.node (.node (.node (.node .nil (⟨1, 11, 4, true⟩, -1) .nil) (⟨1, 11, 7, false⟩, -1) .nil) (⟨1, 11, 7, true⟩, -1) (.node .nil (⟨1, 11, 11, false⟩, -1) .nil)) (⟨1, 11, 11, true⟩, -1) (.node (.node (.node .nil (⟨1, 11, 26, false⟩, -1) .nil) (⟨1, 11, 26, true⟩, -1) .nil) (⟨1, 20, 6, false⟩, -1) (.node .nil (⟨1, 20, 6, true⟩, -1) .nil))))) (⟨1, 20, 15, false⟩, -1) (.node (.node (.node (.node (.node (.node .nil (⟨1, 20, 15, true⟩, -1) .nil) (⟨1, 22, 10, false⟩, -1) .nil) (⟨1, 22, 10, true⟩, -1) (.node (.node .nil (⟨1, 22, 13, false⟩, -1) .nil) (⟨1, 22, 13, true⟩, -1) .nil)) (⟨1, 22, 31, false⟩, -1) (.node (.node (.node .nil (⟨1, 22, 31, true⟩, -1) .nil) (⟨1, 24, 6, false⟩, -1) .nil) (⟨1, 24, 6, true⟩, -1) (.node .nil (⟨1, 24, 15, false⟩, -1) .nil))) (⟨1, 24, 15, true⟩, -1) (.node (.node (.node (.node .nil (⟨1, 26, 20, false⟩, -1) .nil) (⟨1, 26, 20, true⟩, -1) .nil) (⟨1, 26, 22, false⟩, -1) (.node .nil (⟨1, 26, 22, true⟩, -1) .nil)) (⟨1, 26, 24, false⟩, -1) (.node (.node (.node .nil (⟨1, 26, 24, true⟩, -1) .nil) (⟨2, 5, 2, false⟩, -1) .nil) (⟨2, 5, 2, true⟩, -1) (.node .nil (⟨2, 5, 20, false⟩, -1) .nil)))) (⟨2, 5, 20, true⟩, -1) (.node (.node (.node (.node (.node .nil (⟨2, 8, 6, false⟩, -1) .nil) (⟨2, 8, 6, true⟩, -1) .nil) (⟨2, 12, 9, false⟩, -1) (.node (.node .nil (⟨2, 12, 9, true⟩, -1) .nil) (⟨2, 12, 13, false⟩, -1) .nil)) (⟨2, 12, 13, true⟩, -1) (.node (.node (.node .nil (⟨2, 17, 9, false⟩, -1) .nil) (⟨2, 17, 9, true⟩, -1) .nil) (⟨2, 17, 13, false⟩, -1) (.node .nil (⟨2, 17, 13, true⟩, -1) .nil))) (⟨2, 27, 11, false⟩, -1) (.node (.node (.node (.node .nil (⟨2, 27, 11, true⟩, -1) .nil) (⟨2, 28, 2, false⟩, -1) .nil) (⟨2, 28, 2, true⟩, -1) (.node .nil (⟨2, 28, 20, false⟩, -1) .nil)) (⟨2, 28, 20, true⟩, -1) (.node (.node (.node .nil (⟨2, 29, 11, false⟩, -1) .nil) (⟨2, 29, 11, true⟩, -1) .nil) (⟨2, 30, 6, false⟩, -1) (.node .nil (⟨2, 30, 6, true⟩, -1) .nil)))))))
def potential (_i : Fin 7) : Int := match _i.val with | 0 => 0 | 1 => 3 | 2 => 9 | 3 => 0 | 4 => 9 | 5 => 0 | _ => 6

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
