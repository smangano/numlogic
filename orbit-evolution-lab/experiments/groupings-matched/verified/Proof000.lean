import OELGroupingMoves
import OELCoverageIndex
open SmallMachineSlow
open SmallMachineRegular (width)
open OELCoverage (Reader last Index Indexed)
open OELGrouping

namespace Test1494

def witness (_i _j : Fin 8) : Option Nat :=
  match _i.val with | 0 => (match _j.val with | 0 => some 0 | 1 => none | 2 => none | 3 => none | 4 => none | 5 => none | 6 => none | _ => none) | 1 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => some 1 | 4 => none | 5 => none | 6 => some 14 | _ => none) | 2 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => some 2 | 5 => none | 6 => none | _ => none) | 3 => (match _j.val with | 0 => some 3 | 1 => some 6 | 2 => some 12 | 3 => none | 4 => some 24 | 5 => none | 6 => none | _ => none) | 4 => (match _j.val with | 0 => none | 1 => some 4 | 2 => none | 3 => none | 4 => none | 5 => none | 6 => none | _ => none) | 5 => (match _j.val with | 0 => none | 1 => some 5 | 2 => none | 3 => some 10 | 4 => some 92 | 5 => none | 6 => some 332 | _ => some 172) | 6 => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => none | 5 => some 30 | 6 => none | _ => none) | _ => (match _j.val with | 0 => none | 1 => none | 2 => none | 3 => some 50 | 4 => none | 5 => none | 6 => some 100 | _ => none)

def graph : Graph 8 where
  move _i := match _i.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => -2 | 4 => 1 | 5 => -2 | 6 => -2 | _ => -2
  edge i j := (witness i j).isSome

def label (_i : Fin 27) : Fin 8 := match _i.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 2 | 5 => 0 | 6 => 3 | 7 => 4 | 8 => 0 | 9 => 3 | 10 => 5 | 11 => 0 | 12 => 3 | 13 => 0 | 14 => 5 | 15 => 1 | 16 => 0 | 17 => 0 | 18 => 1 | 19 => 0 | 20 => 1 | 21 => 6 | 22 => 0 | 23 => 1 | 24 => 0 | 25 => 7 | _ => 5
def reader : Reader 27 where
  root := 0
  step _i b := match _i.val with | 0 => if b = 0 then 1 else 2 | 1 => if b = 0 then 3 else 4 | 2 => if b = 0 then 5 else 6 | 3 => if b = 0 then 3 else 7 | 4 => if b = 0 then 8 else 9 | 5 => if b = 0 then 3 else 10 | 6 => if b = 0 then 3 else 7 | 7 => if b = 0 then 11 else 12 | 8 => if b = 0 then 13 else 14 | 9 => if b = 0 then 3 else 15 | 10 => if b = 0 then 3 else 15 | 11 => if b = 0 then 16 else 14 | 12 => if b = 0 then 17 else 18 | 13 => if b = 0 then 19 else 20 | 14 => if b = 0 then 3 else 7 | 15 => if b = 0 then 5 else 21 | 16 => if b = 0 then 22 else 23 | 17 => if b = 0 then 1 else 4 | 18 => if b = 0 then 24 else 21 | 19 => if b = 0 then 17 else 18 | 20 => if b = 0 then 5 else 25 | 21 => if b = 0 then 3 else 7 | 22 => if b = 0 then 3 else 15 | 23 => if b = 0 then 24 else 25 | 24 => if b = 0 then 1 else 26 | 25 => if b = 0 then 3 else 7 | _ => if b = 0 then 17 else 18
  pay _ _ := 1
  finish _ := 0
  label u := (label u).val

def vertex (x : Nat) := label (last reader reader.root x)
def pairs : List (State × Fin 27) := [(0, 1), (1, 2), (0, 3), (1, 4), (2, 5), (0, 6), (1, 7), (2, 8), (0, 9), (0, 10), (2, 11), (0, 12), (0, 13), (0, 14), (1, 15), (0, 16), (0, 17), (1, 18), (0, 19), (1, 20), (0, 21), (0, 22), (1, 23), (2, 24), (0, 25), (0, 26)]
def tree : Index 27 := (.node (.node (.node (.node (.node (.node (.node .nil (⟨0, 1, 0, false⟩, -1) .nil) (⟨0, 1, 0, true⟩, -1) (.node .nil (⟨0, 1, 4, true⟩, -4) .nil)) (⟨0, 1, 7, true⟩, -4) (.node (.node .nil (⟨0, 1, 12, false⟩, -1) .nil) (⟨0, 1, 12, true⟩, -1) (.node .nil (⟨0, 1, 19, false⟩, -1) .nil))) (⟨0, 1, 22, false⟩, -1) (.node (.node (.node .nil (⟨0, 3, 0, true⟩, -2) .nil) (⟨0, 3, 1, false⟩, -1) (.node .nil (⟨0, 3, 2, true⟩, -3) .nil)) (⟨0, 3, 3, false⟩, -1) (.node (.node .nil (⟨0, 3, 4, true⟩, -5) .nil) (⟨0, 3, 6, false⟩, -1) (.node .nil (⟨0, 3, 6, true⟩, -1) .nil)))) (⟨0, 3, 7, true⟩, -5) (.node (.node (.node (.node .nil (⟨0, 3, 9, true⟩, -3) .nil) (⟨0, 3, 10, true⟩, -3) (.node .nil (⟨0, 3, 12, true⟩, -2) .nil)) (⟨0, 3, 14, true⟩, -3) (.node (.node .nil (⟨0, 3, 15, true⟩, -3) .nil) (⟨0, 3, 17, false⟩, -1) (.node .nil (⟨0, 3, 18, true⟩, -3) .nil))) (⟨0, 3, 20, true⟩, -3) (.node (.node (.node .nil (⟨0, 3, 21, false⟩, -1) .nil) (⟨0, 3, 21, true⟩, -1) (.node .nil (⟨0, 3, 23, true⟩, -3) .nil)) (⟨0, 3, 25, true⟩, -3) (.node (.node .nil (⟨0, 3, 26, true⟩, -3) .nil) (⟨0, 6, 0, true⟩, -2) (.node .nil (⟨0, 6, 1, false⟩, -1) .nil))))) (⟨0, 9, 2, true⟩, -2) (.node (.node (.node (.node (.node .nil (⟨0, 9, 5, false⟩, -1) .nil) (⟨0, 9, 15, true⟩, -2) (.node .nil (⟨0, 9, 18, true⟩, -2) .nil)) (⟨0, 9, 20, true⟩, -2) (.node (.node .nil (⟨0, 9, 23, true⟩, -2) .nil) (⟨0, 9, 24, false⟩, -1) (.node .nil (⟨0, 10, 2, true⟩, -2) .nil))) (⟨0, 10, 5, false⟩, -1) (.node (.node (.node .nil (⟨0, 10, 15, true⟩, -2) .nil) (⟨0, 10, 18, true⟩, -2) (.node .nil (⟨0, 10, 24, false⟩, -1) .nil)) (⟨0, 12, 4, true⟩, -2) (.node (.node .nil (⟨0, 12, 7, true⟩, -2) .nil) (⟨0, 12, 8, false⟩, -1) (.node .nil (⟨0, 12, 11, false⟩, -1) .nil)))) (⟨0, 13, 7, false⟩, -1) (.node (.node (.node (.node .nil (⟨0, 13, 7, true⟩, -1) .nil) (⟨0, 14, 3, false⟩, -1) (.node .nil (⟨0, 14, 6, true⟩, -2) .nil)) (⟨0, 14, 9, true⟩, -2) (.node (.node .nil (⟨0, 14, 12, true⟩, -2) .nil) (⟨0, 14, 17, false⟩, -1) (.node .nil (⟨0, 14, 21, true⟩, -2) .nil))) (⟨0, 14, 25, true⟩, -2) (.node (.node (.node .nil (⟨0, 16, 15, false⟩, -1) .nil) (⟨0, 16, 15, true⟩, -1) (.node .nil (⟨0, 16, 18, false⟩, -1) .nil)) (⟨0, 16, 18, true⟩, -1) (.node (.node .nil (⟨0, 17, 4, true⟩, -3) .nil) (⟨0, 17, 7, true⟩, -3) .nil))))) (⟨0, 17, 13, false⟩, -1) (.node (.node (.node (.node (.node (.node .nil (⟨0, 17, 16, false⟩, -1) .nil) (⟨0, 19, 7, true⟩, -2) (.node .nil (⟨0, 19, 11, false⟩, -1) .nil)) (⟨0, 21, 3, false⟩, -1) (.node (.node .nil (⟨0, 21, 10, true⟩, -2) .nil) (⟨0, 21, 14, true⟩, -2) (.node .nil (⟨0, 21, 17, false⟩, -1) .nil))) (⟨0, 21, 26, true⟩, -2) (.node (.node (.node .nil (⟨0, 22, 5, false⟩, -1) .nil) (⟨0, 22, 15, true⟩, -2) (.node .nil (⟨0, 22, 18, true⟩, -2) .nil)) (⟨0, 22, 24, false⟩, -1) (.node (.node .nil (⟨0, 25, 3, false⟩, -1) .nil) (⟨0, 25, 12, true⟩, -2) (.node .nil (⟨0, 25, 17, false⟩, -1) .nil)))) (⟨0, 25, 21, true⟩, -2) (.node (.node (.node (.node .nil (⟨0, 26, 7, true⟩, -2) .nil) (⟨0, 26, 11, false⟩, -1) (.node .nil (⟨1, 2, 0, false⟩, -1) .nil)) (⟨1, 2, 0, true⟩, -1) (.node (.node .nil (⟨1, 4, 2, false⟩, -1) .nil) (⟨1, 4, 2, true⟩, -1) (.node .nil (⟨1, 4, 15, false⟩, -1) .nil))) (⟨1, 4, 15, true⟩, -1) (.node (.node (.node .nil (⟨1, 4, 18, false⟩, -1) .nil) (⟨1, 4, 18, true⟩, -1) (.node .nil (⟨1, 4, 20, false⟩, -1) .nil)) (⟨1, 4, 20, true⟩, -1) (.node (.node .nil (⟨1, 4, 23, false⟩, -1) .nil) (⟨1, 4, 23, true⟩, -1) (.node .nil (⟨1, 7, 4, false⟩, -1) .nil))))) (⟨1, 7, 4, true⟩, -1) (.node (.node (.node (.node (.node .nil (⟨1, 7, 7, false⟩, -1) .nil) (⟨1, 7, 7, true⟩, -1) (.node .nil (⟨1, 15, 10, false⟩, -1) .nil)) (⟨1, 15, 10, true⟩, -1) (.node (.node .nil (⟨1, 15, 26, false⟩, -1) .nil) (⟨1, 15, 26, true⟩, -1) (.node .nil (⟨1, 18, 14, false⟩, -1) .nil))) (⟨1, 18, 14, true⟩, -1) (.node (.node (.node .nil (⟨1, 20, 12, false⟩, -1) .nil) (⟨1, 20, 12, true⟩, -1) (.node .nil (⟨1, 23, 21, false⟩, -1) .nil)) (⟨1, 23, 21, true⟩, -1) (.node (.node .nil (⟨2, 5, 2, false⟩, -1) .nil) (⟨2, 5, 2, true⟩, -1) (.node .nil (⟨2, 5, 15, false⟩, -1) .nil)))) (⟨2, 5, 15, true⟩, -1) (.node (.node (.node (.node .nil (⟨2, 5, 18, false⟩, -1) .nil) (⟨2, 5, 18, true⟩, -1) (.node .nil (⟨2, 8, 6, false⟩, -1) .nil)) (⟨2, 8, 6, true⟩, -1) (.node (.node .nil (⟨2, 8, 21, false⟩, -1) .nil) (⟨2, 8, 21, true⟩, -1) (.node .nil (⟨2, 8, 25, false⟩, -1) .nil))) (⟨2, 8, 25, true⟩, -1) (.node (.node (.node .nil (⟨2, 11, 9, false⟩, -1) .nil) (⟨2, 11, 9, true⟩, -1) (.node .nil (⟨2, 11, 12, false⟩, -1) .nil)) (⟨2, 11, 12, true⟩, -1) (.node (.node .nil (⟨2, 24, 7, false⟩, -1) .nil) (⟨2, 24, 7, true⟩, -1) .nil))))))
def potential (_i : Fin 8) : Int := match _i.val with | 0 => 0 | 1 => 3 | 2 => 9 | 3 => 0 | 4 => 6 | 5 => 0 | 6 => 0 | _ => 0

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
