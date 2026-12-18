import SmallMachineU

/-!
# The odd update is a three-wire Boolean rule

When a one always resets the carry to 2, the next emission flips precisely
when the preceding two input bits in reading order are 1 then 0.
-/

namespace SmallMachineU
open SmallMachineSlow SmallMachineFiveArithmetic

theorem even_U {x : Nat} (h : x%2 = 0) : U x = x/2 := by rw [U,rule,if_pos h]

private theorem head (q : State) (x : Nat) :
    (value true q x).testBit 0 = decide (emit q (low x) = 1) := by
  have a := arithmetic true q (low x) (x/2)
  rw [show 2*(x/2)+(low x).val = x by simp only [low, Fin.val_mk]; omega] at a
  have b : emit q (low x) < 2 := Nat.mod_lt _ (by decide)
  rw [Nat.testBit_zero, show value true q x % 2 = emit q (low x) by omega]

private theorem tail (q : State) (x i : Nat) :
    (value true q x).testBit (i+1) =
      (value true (dest true q (low x)) (x/2)).testBit i := by
  have a := arithmetic true q (low x) (x/2)
  rw [show 2*(x/2)+(low x).val = x by simp only [low, Fin.val_mk]; omega] at a
  have b : emit q (low x) < 2 := Nat.mod_lt _ (by decide)
  rw [Nat.testBit_succ, show value true q x / 2 =
    value true (dest true q (low x)) (x/2) by omega]

private theorem cell (q : State) (x i : Nat) :
    (value true q x).testBit (i+2) =
    (x.testBit (i+2) ^^ (x.testBit i && !(x.testBit (i+1)))) := by
  induction i generalizing q x with
  | zero =>
    have table : ∀ (a : State) (b c d : Bit),
        decide (emit (dest true (dest true a b) c) d = 1) =
        (decide (d.val = 1) ^^ (decide (b.val = 1) && !decide (c.val = 1))) := by
      decide
    rw [tail,tail,head,table]
    simp only [Nat.testBit_succ,Nat.testBit_zero,low,Fin.val_mk]
    rfl
  | succ i ih =>
    rw [tail,ih,Nat.testBit_succ x (i+2),Nat.testBit_succ x i,Nat.testBit_succ x (i+1)]

theorem odd_low {x : Nat} (h : x%2 = 1) : (U x).testBit 0 = x.testBit 1 := by
  have table : ∀ b : Bit, emit 2 b = b.val := by decide
  rw [U,rule,if_neg (by omega), head,table,Nat.testBit_succ,Nat.testBit_zero]
  rfl

theorem odd_cell {x : Nat} (h : x%2 = 1) (i : Nat) :
    (U x).testBit (i+1) =
      (x.testBit (i+2) ^^ (x.testBit i && !(x.testBit (i+1)))) := by
  rw [U,rule,if_neg (by omega)]
  cases i with
  | zero =>
    have table : ∀ (c d : Bit), decide (emit (dest true 2 c) d = 1) =
        (decide (d.val = 1) ^^ !decide (c.val = 1)) := by decide
    rw [tail,head,table,Nat.testBit_zero x,h]
    simp only [Nat.testBit_succ,Nat.testBit_zero,low,Fin.val_mk,decide_true,Bool.true_and]
    rfl
  | succ i =>
    rw [cell,Nat.testBit_succ x (i+2),Nat.testBit_succ x i,Nat.testBit_succ x (i+1)]

end SmallMachineU
