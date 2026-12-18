import LatticePeriodBase

/-! Shared executable definitions for checking signed supports. Keep the
two large nonnegative searches out of the compiled replay library. -/
namespace Lattice2465

def branchVal (even : Bool) (x : Int) : Int :=
  if even then x / 2 else (3*x + x%2) / 2

def tick (xs : List Int) : List Int :=
  xs.map (branchVal (xs.all (fun v => v % 2 == 0)))

def runList (xs : List Int) : Nat → List Int
  | 0 => xs
  | d+1 => tick (runList xs d)

def sameValues (xs ys : List Int) : Bool :=
  xs.all (fun x => x == 0 || ys.contains x) &&
  ys.all (fun y => y == 0 || xs.contains y)

def selections {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let rest := selections xs
    rest ++ rest.map (x :: ·)

theorem selections_filter {α : Type} (f : α → Bool) (l : List α) :
    l.filter f ∈ selections l := by
  induction l with
  | nil => simp [selections]
  | cons x xs ih =>
    rw [selections, List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)
    · exact List.mem_append_left _ ih

def phaseOK (p : Nat) (rs : List (List Int)) (xs : List Int) : Bool :=
  (runList xs p == xs) && (List.range p).all fun d =>
    d == 0 || !rs.any (sameValues (runList xs d))

/-- Validate a list of reduced signed orbits of a given period. The empty
support represents the zero tuple. Completeness is a separate obligation. -/
def ValidReps (p : Nat) (rs : List (List Int)) : Bool :=
  decide (0 < p) &&
  rs.all (fun xs => decide (xs.Nodup ∧ (0 : Int) ∉ xs) && phaseOK p rs xs) &&
  decide (rs.Pairwise (fun xs ys => sameValues xs ys = false))

namespace NegativeSearch

def accepted (p : Nat) (reps : List (List Int)) (xs : List Int) : Bool :=
  tick xs == xs || runList xs p != xs ||
  (List.range p).any fun t => reps.any (sameValues (runList xs t))

end NegativeSearch
end Lattice2465
