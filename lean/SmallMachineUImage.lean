import SmallMachineUFront
import SmallMachineUSparse

/-!
# Coordinates for the exhaustion image of the alternative five-state machine

The state held just after the last original wire is read is even.
Its half uses only the even-numbered wires. We count those wires from zero.
-/
namespace SmallMachineU.Image
open SmallMachineRegular

/-- XOR of the first s packed bits. -/
def weight (x : Nat) : Nat → Bool
  | 0 => false
  | i+1 => weight x i ^^ x.testBit (2*i)

/-- x is the packed representation on even positions, before multiplying by 2. -/
def Shape (s x : Nat) : Prop :=
  width x + 1 = 2*s ∧ Sparse x ∧ weight x s = true

/-- Observe exactly at exhaustion, counting odd inputs before the observation. -/
def Reached (s y : Nat) : Prop :=
  ∃ x, 0 < x ∧ ones x (width x) = s ∧ orbit x (width x) = y

end SmallMachineU.Image
