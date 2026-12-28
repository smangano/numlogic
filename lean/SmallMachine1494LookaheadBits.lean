import SmallMachine1494LookaheadBlocks
import SmallMachine1494LookaheadGame

/-!
# Bit sets for the 1494 safety game

A bit at position j means that the boundary with binary value j is
allowed. The first lift is the least significant bit. A stride h lets
h independent copies of the same computation share the operations.
-/

namespace SmallMachine1494Symbolic.Delay.Packed
open SmallMachineSlow SmallMachine1494Lift

def pack : Nat → Boundary → Nat
  | 0, _ => 0
  | d+1, s => 2 * pack d (fun i => s (i+1)) + (s 0).val

theorem pack_lt (d : Nat) (s : Boundary) : pack d s < 2^d := by
  induction d generalizing s with
  | zero => exact Nat.zero_lt_one
  | succ d ih =>
    rw [pack,Nat.pow_succ]
    have h := ih (fun i => s (i+1))
    have h0 := (s 0).isLt
    omega

def stripe : Nat → Nat → Nat
  | 0, h => 2^h - 1
  | d+1, h =>
    let lo := stripe d h
    lo ||| (lo <<< (2^d * (2*h)))

def merge (d h x y : Nat) : Nat :=
  let m := stripe d h
  (x &&& m) ||| (y &&& (m <<< h))

def step (d h : Nat) (q : Tag → Nat) (p : Tag) : Nat :=
  if p = 0 then merge d h (q 0 ||| (q 1 >>> h)) (q 3 <<< h)
  else if p = 1 then merge d h 0 (q 2)
  else if p = 2 then merge d h (q 0 >>> h) (q 3)
  else merge d h (q 1) (q 2 <<< h)

def rows : Nat → Nat → Nat → Tag → Nat
  | 0, _, m => fun _ => m
  | d+1, h, m => step d h (rows d (2*h) m)

def pre (d : Nat) (w : List Tag) (m : Nat) : Nat :=
  w.foldr (fun p q => rows d 1 q p) m

def Mem (d m : Nat) (s : Boundary) : Prop := m.testBit (pack d s) = true

end SmallMachine1494Symbolic.Delay.Packed
