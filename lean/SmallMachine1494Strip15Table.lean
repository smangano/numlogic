import SmallMachine1494Strip15Graph
import SmallMachine1494Strip15Scan

/-! Build the table directly from the 1494 scanner, including zero padding. -/

namespace SmallMachine1494.Strip15
open SmallMachineSlow Improved

def packed (x : Nat) (q : State) : Nat :=
  let p := act 15 x q
  3 * p.2 + p.1.val

def table : Array Triple := (Array.range 32768).map fun x =>
  (packed x 0, packed x 1, packed x 2)

/-- The extra index zero is the dead node. The number of nodes is a
reproducibility check, not a premise of the bound. -/
def replay (t : Array Triple) : Bool :=
  let c := generate t 3529203 60
  c.graph.nodes.size == 3529204 && check t c

end SmallMachine1494.Strip15
