import SmallMachine1494SymbolicPrefix

/-!
# First crossings in the controlled high rows of 1494

A first crossing may use fewer ticks than the budget. At each earlier
vertex the row must still be below the given threshold.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Free

/-- From x, reach the threshold h for the first time at y within d ticks. -/
inductive Within (h : Nat) : Nat → Nat → Nat → Prop
  | hit {d y} : h ≤ y → Within h d y y
  | step {d x y z} : x < h → Step x y → Within h d y z → Within h (d+1) x z

/-- Start at the first positive row. A level counts a new record above 1. -/
inductive Record (D : Nat) : Nat → Nat → Prop
  | base : Record D 0 1
  | next {k x y} : Record D k x → Within (2^(k+1)) D x y → Record D (k+1) y

end SmallMachine1494Symbolic
