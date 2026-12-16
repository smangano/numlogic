import Std

/-!
# Reversible finite-state transducers on low-bit-first streams

One machine runs at every width. Its reachable states have an explicit
finite bound. The two possible output permutations copy or flip the bit.
-/
namespace CollatzMultiplier

structure Machine where
  State : Type
  start : State
  q : Nat
  encode : State → Fin q
  inj : Function.Injective encode
  flip : State → Bool
  next : State → Nat → State

def bit (f : Bool) (u : Nat) : Nat := if f then 1-u else u

def Machine.read (M : Machine) (s : M.State) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => bit (M.flip s) (x%2) + 2 * M.read (M.next s (x%2)) n (x/2)

def Machine.run (M : Machine) (n x : Nat) := M.read M.start n x

end CollatzMultiplier
