import SmallMachineBound

/-!
# Diagonal levels of the scanner diagram

Claude's coordinates, 24 December 2026. A cell is a scanner state paired
with the bit it is about to read. On level s the t-th cell is at bit
s − 2t in tick t. The left end sees the next seed bit. At the right end
a new scanner starts precisely when the old level number is odd.
-/
namespace SmallMachineDiagonal
open SmallMachineSlow

abbrev Cell := Fin 6

def mk (q : State) (b : Bit) : Cell := ⟨2*q.val + b.val, by omega⟩
def st (c : Nat) (y : Cell) : State := ⟨(c / 6^y.val % 6) / 2, by omega⟩
def emit (c : Nat) (y : Cell) : Bit := ⟨c / 6^y.val % 6 % 2, by omega⟩

def sweep (c : Nat) (grow : Bool) (b : Bit) : List Cell → List Cell
  | [] => if grow then [mk 0 b] else []
  | y :: ys => mk (st c y) b :: sweep c grow (emit c y) ys

def odd (s : Nat) : Bool := s % 2 == 1

def level (c x : Nat) : Nat → List Cell
  | 0 => [mk 0 (low x)]
  | s+1 => sweep c (odd s) (low (x / 2^(s+1))) (level c x s)

def trim (q : Cell) (ys : List Cell) := ys.dropWhile (· == q)

def double (c : Nat) (p : Bool) (ys : List Cell) :=
  sweep c (!p) 0 (sweep c p 0 ys)

end SmallMachineDiagonal
