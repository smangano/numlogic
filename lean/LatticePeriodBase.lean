import Lattice2465Integer

namespace Lattice2465
variable {n : Nat}

def Least (z : Fin n → Int) (p : Nat) : Prop :=
  0 < p ∧ orbit z p = z ∧ ∀ d, 0 < d → d < p → orbit z d ≠ z

def Listed (p : Nat) : Prop := p = 2 ∨ p = 5 ∨ p = 8 ∨ p = 46

def Supports (z : Fin n → Int) (xs : List Int) : Prop :=
  ∀ x : Int, x ≠ 0 → ((∃ i, z i = x) ↔ x ∈ xs)

end Lattice2465
