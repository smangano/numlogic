import SmallMachinePump

/-!
# The absorption family for scanner 315

Written high digit first in base four, the core is 212 followed by h
copies of 012. The suffix appends r digits of the alternating sequence
1212… to this even core. The binary words in the scanner API run in
the other direction, starting at the least significant bit.
-/

namespace SmallMachine315
open SmallMachinePump

def core : Nat → Nat
  | 0 => 38
  | h+1 => 64 * core h + 6

def suffix : Nat → Nat → Nat
  | 0, x => x
  | r+1, x => 4 * suffix r x + 1 + suffix r x % 2

def Z (h r : Nat) := suffix r (core h)

def repeatWord (w : Word) : Nat → Word
  | 0 => []
  | n+1 => w ++ repeatWord w n

theorem repeatWord_length (w : Word) (n : Nat) :
    (repeatWord w n).length = n * w.length := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih => simp [repeatWord, ih, Nat.succ_mul, Nat.add_comm]

end SmallMachine315
