import Lattice2465Sound
import Lattice2465Eval

/-!
# No integer lattice cycle has all-even frequency 24/65

Albertin, Bradshaw and Nguyen, §5, Open Problem 1. The dimension, tuple
and positive return time are arbitrary. See Lattice2465Integer for the
shared-branch rule and Lattice2465Eval for the sole native computation.
-/

namespace Lattice2465

/-- Any positive return time is allowed, including multiples of a least period. -/
theorem no_24_65 {n : Nat} (z : Fin n → Int) (p : Nat)
    (hp : 0 < p) (closed : orbit z p = z) : 65 * evenCount z p ≠ 24 * p :=
  exclusion_of_sweep exhaustive z p hp closed

end Lattice2465
