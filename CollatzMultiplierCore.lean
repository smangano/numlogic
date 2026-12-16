import Std

/-!
# Normalized odd-multiplier shortcuts at finite precision

Each step uses up one low bit. A translator matches every available
precision through a given width N, and commutes with one step.
-/

namespace CollatzMultiplier

def step (a x : Nat) := if x%2=0 then x/2 else (a*x+1)/2

def iterate (a x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => iterate a (step a x) k

def oddCount (a x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (if x%2=0 then 0 else 1) + oddCount a (step a x) k

structure Translator (a b N : Nat) (H : Nat → Nat) : Prop where
  iso : ∀ n, n ≤ N → ∀ x y : Nat, (H x % 2^n = H y % 2^n ↔ x % 2^n = y % 2^n)
  clock : ∀ n, n < N → ∀ x, H (step a x) % 2^n = step b (H x) % 2^n

theorem step_add (a x t : Nat) (_ha : a%2=1) :
    step a (x+2*t) = step a x + (if x%2=0 then 1 else a)*t := by
  unfold step
  rw [Nat.add_mul_mod_self_left, Nat.mul_add, Nat.mul_left_comm a 2]
  split <;> omega

theorem step_congr {a n x y : Nat} (ha : a%2=1) (e : x % 2^(n+1) = y % 2^(n+1)) :
    step a x % 2^n = step a y % 2^n := by
  have cut (z : Nat) : step a z % 2^n = step a (z % 2^(n+1)) % 2^n := by
    have split : z = z % 2^(n+1) + 2*(2^n*(z / 2^(n+1))) := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ', Nat.mod_add_div]
    conv => lhs; rw [split, step_add _ _ _ ha, Nat.mul_left_comm _ (2^n),
      Nat.add_mul_mod_self_left]
  rw [cut x, cut y, e]

end CollatzMultiplier
