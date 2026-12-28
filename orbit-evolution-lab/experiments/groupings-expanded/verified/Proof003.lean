import OELGroupingMoves
import OELCoverageIndex
open SmallMachineSlow
open SmallMachineRegular (width)
open OELCoverage (Reader last Index Indexed)
open OELGrouping

namespace Test1494

def witness (_i _j : Fin 3) : Option Nat :=
  match _i.val with | 0 => (match _j.val with | 0 => some 0 | 1 => none | _ => none) | 1 => (match _j.val with | 0 => none | 1 => some 2 | _ => some 1) | _ => (match _j.val with | 0 => some 3 | 1 => some 6 | _ => some 10)

def graph : Graph 3 where
  move _i := match _i.val with | 0 => 0 | 1 => 1 | _ => -2
  edge i j := (witness i j).isSome

def label (_i : Fin 5) : Fin 3 := match _i.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | _ => 2
def reader : Reader 5 where
  root := 0
  step _i b := match _i.val with | 0 => if b = 0 then 1 else 2 | 1 => if b = 0 then 1 else 2 | 2 => if b = 0 then 3 else 4 | 3 => if b = 0 then 1 else 4 | _ => if b = 0 then 1 else 2
  pay _ _ := 1
  finish _ := 0
  label u := (label u).val

def vertex (x : Nat) := label (last reader reader.root x)
def pairs : List (State × Fin 5) := [(0, 1), (1, 2), (2, 3), (0, 4)]
def tree : Index 5 := (.node (.node (.node (.node (.node .nil (⟨0, 1, 0, false⟩, -1) .nil) (⟨0, 1, 0, true⟩, -1) .nil) (⟨0, 1, 1, false⟩, -1) (.node (.node .nil (⟨0, 1, 2, false⟩, -1) .nil) (⟨0, 1, 2, true⟩, -1) .nil)) (⟨0, 1, 3, false⟩, -1) (.node (.node (.node .nil (⟨0, 1, 4, false⟩, -1) .nil) (⟨0, 1, 4, true⟩, -1) .nil) (⟨0, 4, 0, true⟩, -2) (.node (.node .nil (⟨0, 4, 1, false⟩, -1) .nil) (⟨0, 4, 2, true⟩, -2) .nil))) (⟨0, 4, 3, false⟩, -1) (.node (.node (.node (.node .nil (⟨0, 4, 4, true⟩, -2) .nil) (⟨1, 2, 0, false⟩, -1) .nil) (⟨1, 2, 0, true⟩, -1) (.node (.node .nil (⟨1, 2, 2, false⟩, -1) .nil) (⟨1, 2, 2, true⟩, -1) .nil)) (⟨1, 2, 4, false⟩, -1) (.node (.node (.node .nil (⟨1, 2, 4, true⟩, -1) .nil) (⟨2, 3, 2, false⟩, -1) .nil) (⟨2, 3, 2, true⟩, -1) (.node (.node .nil (⟨2, 3, 4, false⟩, -1) .nil) (⟨2, 3, 4, true⟩, -1) .nil))))
def potential (_i : Fin 3) : Int := match _i.val with | 0 => 0 | 1 => 0 | _ => 0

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

theorem feasible : Certificate graph (1) 1 0 potential := by decide +kernel
theorem bound (x t : Nat) :
    1 * ((width (run 1494 x t) : Int) - width x) ≤ (1) * t + 0 :=
  tracks.bound feasible x t


#print axioms bound
#print axioms realized
end Test1494
