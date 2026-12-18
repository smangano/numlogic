import LatticeReduced
import Lattice2465Search

/-! Candidate reduced cycles of the lattice map. Each listed support names
one phase, with zero and multiplicities suppressed. Both completeness and
the absence of duplicate phase choices have to be proved separately. -/
namespace Lattice2465

def periods : List Nat := [2, 5, 8, 46]

def catalog : Nat → List (List Int)
  | 2 => [[1]]
  | 5 => [[2,3]]
  | 8 => [[4,15], [9,10], [10,15], [13,15], [9,19],
          [4,6,9], [4,6,15], [4,9,10], [4,9,15], [4,10,15], [6,9,10],
          [6,10,15], [9,10,15], [6,9,13], [6,13,15], [9,13,15],
          [4,6,9,10], [4,6,9,15], [4,6,10,15], [4,9,10,15],
          [6,9,10,15], [6,9,13,15], [4,6,9,10,15]]
  | 46 => [[182,255]]
  | _ => []

/-- Ignore the phase at which the search found the candidate. -/
def arrives (xs : List Int) : Bool :=
  (List.range 46).any fun t =>
    let ys := runList xs t
    periods.any fun p => (catalog p).any (sameValues ys)

def rowValues (rs : List Row) : List Int := rs.map (fun r => Int.ofNat r.v)

/-- A stop is allowed only if all compatible nonzero subtuples
reach one of the 26 supports. The size guard limits work at a stop. -/
def resolved (t a : Nat) (rs : List Row) : Bool :=
  shortReturn t rs && decide (rs.length ≤ 7) &&
  (selections rs).all fun sub =>
    !(sub.any (fun r => r.v != 0)) || !covered a sub || arrives (rowValues sub)

def classify (base : Nat) : Nat → Nat → Nat → Nat → List Row → Bool
  | 0, _, _, _, _ => false
  | fuel+1, t, a, x, rs =>
    resolved t a rs ||
    ((!(rs.any (fun r => r.v % 2 == 1)) ||
      let y := (3*x+1)/2
      !enough base y (t+1) (a+1) ||
      classify base fuel (t+1) (a+1) y (rs.map (up t))) &&
     (t == 0 || x % 2 != 0 ||
      let es := halves t rs
      !covered a es || classify base fuel (t+1) a (x/2) es))

def classRoot (m : Nat) : Bool :=
  classify (m^41) 2300 0 0 m ((List.range (m+1)).map (fun v => ⟨v,0,0⟩))

def classSweep : Bool :=
  ((List.range 1192).map (fun m => Task.spawn (fun _ => classRoot m))).all Task.get

end Lattice2465
