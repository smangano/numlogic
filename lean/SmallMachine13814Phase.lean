import SmallMachine13814First

/-! # 13814 above a permanent block

The phase is the phase at the current cut, including any advances from
zero-time removals. The free evolution below advances one tick at a time
without removing anything. A wait ends at its first event, possibly at zero.
-/

namespace SmallMachine13814.Sync
open SmallMachineSlow

abbrev Phase := Fin 6
abbrev Pair := Phase × Nat

def P (i : Phase) : Nat := [29,10,23,9,20,27][i.val]'i.isLt
def V (i : Phase) : Nat := [23,9,21,26,29,11][i.val]'i.isLt
def W (i : Phase) : Nat := [15,21,27,29,11,23][i.val]'i.isLt
def L (i : Phase) : Nat := [3,5,11,13,3,3][i.val]'i.isLt
def q (i : Phase) : Nat := [0,1,0,1,1,1][i.val]'i.isLt

def G (i : Phase) (u : Nat) : Nat := tick 13814 (u ^^^ q i)

def step (p : Pair) : Pair := (p.1 + 1, G p.1 p.2)

def steps (p : Pair) : Nat → Pair
  | 0 => p
  | n+1 => step (steps p n)

theorem steps_add (p : Pair) (m n : Nat) :
    steps p (m+n) = steps (steps p m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, steps, ih, steps]

def Ending (p : Pair) : Prop := p.2 = 0 ∨ p.2 = 1 ∨ p.2 = L p.1

def Extension (p : Pair) : Prop := p.2%32 = V p.1 ∨ p.2%32 = W p.1

def Event (p : Pair) : Prop := Ending p ∨ Extension p

def win (p : Pair) : Pair := (p.1, p.2%4096)

end SmallMachine13814.Sync
