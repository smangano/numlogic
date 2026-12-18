import SmallMachineRankLower

/-!
# Removing the same columns from every track of a synchronous scan

A cut is described by the number of columns already read. The corresponding
binary place depends on which end of each word was aligned. Exactly the
digits between the two cuts are removed.
-/

namespace SmallMachineRank.Cut
open SmallMachineRegular SmallMachineU.EnvelopeLower

def word (high : Bool) (x : Nat) : List Bool :=
  if high then (bits x).reverse else bits x

def place (high : Bool) (x k : Nat) : Nat :=
  if high then width x - k else k

def splice (high : Bool) (x i j : Nat) : Nat :=
  let lo := place high x (if high then j else i)
  let hi := place high x (if high then i else j)
  x / 2^hi * 2^lo + x % 2^lo

end SmallMachineRank.Cut
