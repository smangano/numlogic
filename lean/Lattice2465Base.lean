import Std

namespace Lattice2465

/-- A nonzero cycle whose all-even fraction is at least 24/65.
Coordinates may be repeated or zero. Time starts at zero. -/
structure Cycle (n : Nat) where
  v : Nat → Fin n → Nat
  x : Nat → Nat
  active : Nat → Bool
  a : Nat → Nat
  period : Nat
  pos : 0 < period
  periodic : ∀ t, v (t + period) = v t
  count0 : a 0 = 0
  count : ∀ t, a (t+1) = a t + (if active t then 1 else 0)
  ratio : 65 * a period ≤ 41 * period
  branch : ∀ t, active t = true ↔ ∃ i, v t i % 2 = 1
  step : ∀ t i, v (t+1) i = if active t then (3 * v t i + 1) / 2 else v t i / 2
  upper : ∀ t i, v t i ≤ x t
  attains : ∀ t, ∃ i, v t i = x t
  maxstep : ∀ t, x (t+1) = if active t then (3 * x t + 1) / 2 else x t / 2
  positive : ∀ t, 0 < x t

/-- The boundary case used in the exclusion of the exact fraction. -/
def ExactRatio {n : Nat} (c : Cycle n) : Prop := 65 * c.a c.period = 41 * c.period

def Good {n : Nat} (c : Cycle n) : Prop :=
  c.active 0 = true ∧ c.x 0 ≤ 1191 ∧
  ∀ t, (c.x 0)^41 * 2^(65*c.a t) ≤ (c.x t)^41 * 2^(41*t)

end Lattice2465
