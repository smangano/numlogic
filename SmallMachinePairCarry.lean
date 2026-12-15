import SmallMachineSwitch
import SmallMachineUSparse

/-!
# Carry propagation at the boundary of an arbitrary switch

The high part of an odd tick has just one possible exceptional wire.
For an alternating placement of bits, the first tick of a pair must
avoid that wire. The second tick can use it as an extra constant.
-/

namespace SmallMachinePairCarry
open SmallMachineSlow SmallMachineFiveArithmetic SmallMachineSwitch SmallMachineU

variable {Q x : Nat}

/-- The bit emitted from the first high wire is still in the low part.
After that emission, carry 2 on a zero is the only way to see carry 1. -/
private theorem head_tail (c : State) (h : Nat) :
    value true c h % 2 = emit c (low h) ∧
    value true c h / 2 = value true (dest true c (low h)) (h/2) := by
  have eq := arithmetic true c (low h) (h/2)
  rw [show 2*(h/2)+(low h).val = h by simp only [low, Fin.val_mk]; omega] at eq
  have lt : emit c (low h) < 2 := Nat.mod_lt _ (by decide)
  omega

theorem first_wire (c : State) (h : Nat) :
    (value true c h / 2).testBit 0 =
      (h.testBit 1 ^^ decide (c = 2 ∧ h%2 = 0)) := by
  have table : ∀ (q : State) (b d : Bit),
      decide (emit (dest true q b) d = 1) =
      (decide (d.val = 1) ^^ decide (q = 2 ∧ b.val = 0)) := by decide
  rw [(head_tail _ _).2, Nat.testBit_zero, (head_tail _ _).1, table,
    Nat.testBit_succ, Nat.testBit_zero]
  rfl

/-- Two high input bits suffice to remove all dependence on the incoming
carry, so all remaining wires obey the same local rule as U. -/
theorem later_wire (c : State) (h i : Nat) :
    (value true c h / 2).testBit (i+1) =
      (h.testBit (i+2) ^^ (h.testBit i && !(h.testBit (i+1)))) := by
  have sync : ∀ (q : State) (a b : Bit),
      dest true (dest true q a) b = dest true (dest true 2 a) b := by decide
  have eq : value true c h / 2 / 2 = value true 2 h / 2 / 2 := by
    rw [(head_tail c h).2, (head_tail _ _).2, sync, (head_tail 2 h).2,
      (head_tail (dest true 2 _) _).2]
  have t := odd_cell (x := 2*h+1) (by omega) (i+1)
  rw [U,rule,if_neg (by omega),Nat.testBit_succ (2*h+1) (i+2),
    Nat.testBit_succ (2*h+1) i,Nat.testBit_succ (2*h+1) (i+1),
    show (2*h+1)/2 = h by omega] at t
  rw [Nat.testBit_succ,eq,Nat.testBit_div_two,Nat.testBit_div_two]
  exact t

private theorem carry_value (pos : 0 < Q) (x : Nat) :
    (carry Q x).val = (3*(x%Q)+1)/Q := by
  have := Nat.mod_lt x pos
  dsimp [carry]
  split
  · rw [Nat.div_eq_of_lt (by omega)]; rfl
  split
  · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]; rfl
  rw [Nat.div_eq_of_lt_le (k := 2) (by omega) (by omega)]; rfl

private theorem parity (even : Q%2=0) (x : Nat) : (x%Q)%2=x%2 :=
  Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero even)

/-- Splitting a tick at an even cutoff gives the usual even shift or
the high scan with the carry supplied by the low residue. -/
theorem high (pos : 0 < Q) (even : Q%2=0) (x : Nat) :
    step Q x / Q =
      if (x%Q)%2 = 0 then x/Q/2 else value true (carry Q x) (x/Q) / 2 := by
  rw [parity even]
  rcases Nat.mod_two_eq_zero_or_one x with he|ho
  · rw [even_step Q he,if_pos he,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm]
  rw [odd_step Q ho,if_neg (by omega),Nat.add_mul_div_left _ _ pos,
    Nat.div_div_eq_div_mul,Nat.mul_comm 2 Q, ← Nat.div_div_eq_div_mul]
  have eq : 3*x+1 = 3*(x%Q)+1+Q*(3*(x/Q)) := by
    rw [Nat.mul_left_comm Q 3]
    have := Nat.mod_add_div x Q
    omega
  rw [eq,Nat.add_mul_div_left _ _ pos,value,carry_value pos]
  omega

/-- Low residue transition given the current lowest high bit. -/
def nextLow (Q L a : Nat) := (rule false L + Q/2*a) % Q

private theorem plainOdd {x : Nat} (odd : x%2 = 1) :
    rule false x = (3*x+1)/2 := by
  have s := shortcut (x/2)
  rw [show 2*(x/2)+1 = x by omega] at s
  omega

theorem low_step (even : Q%2=0) (x : Nat) :
    step Q x % Q = nextLow Q (x%Q) (x/Q%2) := by
  have two : Q/2*2=Q := by omega
  have twice : Q*(x/Q)=2*(Q/2*(x/Q)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2, two]
  have split : Q/2*(x/Q) = Q/2*(x/Q%2) + Q*(x/Q/2) := by
    have := congrArg (Q/2 * ·) (Nat.mod_add_div (x/Q) 2)
    dsimp only at this
    rw [Nat.mul_add,← Nat.mul_assoc,two] at this
    exact this.symm
  have := Nat.mod_add_div x Q
  rw [low_bits,nextLow]
  rcases Nat.mod_two_eq_zero_or_one x with he|ho
  · rw [rule, if_pos he, rule, if_pos ((parity even x).trans he),
      show x/2 = x%Q/2 + Q/2*(x/Q) by omega, split,← Nat.add_assoc,
      Nat.add_mul_mod_self_left]
  rw [plainOdd ho,plainOdd ((parity even x).trans ho),
    show (3*x+1)/2 = (3*(x%Q)+1)/2 + Q/2*(x/Q) + Q*(x/Q) by omega,
    Nat.add_mul_mod_self_left,split,← Nat.add_assoc,Nat.add_mul_mod_self_left]

/-- True precisely at the exceptional output wire. -/
def spill (Q x : Nat) : Bool :=
  decide ((x%Q)%2 = 1 ∧ 2*Q ≤ 3*(x%Q)+1 ∧ x/Q%2 = 0)

def oddLow (Q x : Nat) : Bool := decide ((x%Q)%2 = 1)

private theorem carry_two (Q x : Nat) :
    carry Q x = 2 ↔ 2*Q ≤ 3*(x%Q)+1 := by
  dsimp [carry]
  split
  · exact iff_of_false (by decide) (by omega)
  split
  · exact iff_of_false (by decide) (by omega)
  exact iff_of_true rfl (by omega)

/-- The incoming carry only affects wire 0. -/
theorem high_low (pos : 0 < Q) (even : Q%2=0) (x : Nat) :
    (step Q x/Q).testBit 0 = ((x/Q).testBit 1 ^^ spill Q x) := by
  rw [high pos even,spill]
  rcases Nat.mod_two_eq_zero_or_one (x%Q) with he|ho
  · rw [if_pos he,Nat.testBit_div_two,he]; simp
  rw [if_neg (by omega), first_wire]
  simp [carry_two,ho]

theorem high_cell (pos : 0 < Q) (even : Q%2=0) (x i : Nat) :
    (step Q x/Q).testBit (i+1) = ((x/Q).testBit (i+2) ^^
      (oddLow Q x && (x/Q).testBit i && !(x/Q).testBit (i+1))) := by
  rw [high pos even,oddLow]
  rcases Nat.mod_two_eq_zero_or_one (x%Q) with he|ho
  · rw [if_pos he,Nat.testBit_div_two,he]; simp
  rw [if_neg (by omega),later_wire,ho]; simp

/-- At the middle of a pair only odd-numbered wires may be lit. -/
def OddWires (h : Nat) : Prop := ∀ i, h.testBit (2*i) = false

theorem first_support (pos : 0 < Q) (even : Q%2=0)
    (s : Sparse (x/Q)) (ok : spill Q x = false) :
    OddWires (step Q x/Q) := by
  intro i
  cases i with
  | zero => rw [Nat.mul_zero, high_low pos even, ok, s 0]; rfl
  | succ i =>
    rw [show 2*(i+1) = (2*i+1)+1 by omega,high_cell pos even,
      show 2*i+1+2 = 2*(i+1)+1 by omega,s (i+1),s i]
    simp

/-- Excluding the forbidden choice is necessary as well as sufficient
for alternating support at the middle of the pair. -/
theorem first_support_iff (pos : 0 < Q) (even : Q%2=0) (s : Sparse (x/Q)) :
    OddWires (step Q x/Q) ↔ spill Q x = false := by
  refine ⟨fun mid => ?_, first_support pos even s⟩
  have e := mid 0
  rw [Nat.mul_zero,high_low pos even,s 0,Bool.false_xor] at e
  exact e

theorem second_support (pos : 0 < Q) (even : Q%2=0) (s : OddWires (x/Q)) :
    Sparse (step Q x/Q) := by
  intro i
  rw [high_cell pos even,show 2*i+2 = 2*(i+1) by omega,s (i+1),s i]
  simp

theorem oddWires_even {h : Nat} (s : OddWires h) : h % 2 = 0 := by
  have zero := s 0
  rw [Nat.mul_zero,Nat.testBit_zero,decide_eq_false_iff_not] at zero
  omega

/-- Pack alternating wires, with coefficient 0 on the first allowed wire. -/
def packEven (h i : Nat) : Bool := h.testBit (2*i)
def packOdd (h i : Nat) : Bool := h.testBit (2*i+1)

/-- Coefficients of z C = (1 + p z) A + A(0), starting at power one. -/
theorem first_coeff (pos : 0 < Q) (even : Q%2=0)
    (s : Sparse (x/Q)) (i : Nat) :
    packOdd (step Q x/Q) i =
      (packEven (x/Q) (i+1) ^^ (oddLow Q x && packEven (x/Q) i)) := by
  unfold packEven packOdd
  rw [high_cell pos even, s i, show 2*i+2 = 2*(i+1) by omega]
  simp

def delta (Q M : Nat) : Bool := decide (M%2 = 1 ∧ 2*Q ≤ 3*M+1)

theorem allowed_iff (Q x : Nat) :
    (x/Q%2 ≠ 0 ∨ delta Q (x%Q) = false) ↔ spill Q x = false := by
  simp only [delta, spill,decide_eq_false_iff_not]
  omega

/-- Constant coefficient of A' = (1 + q z) C + δ. -/
theorem second_zero (pos : 0 < Q) (even : Q%2=0) (s : OddWires (x/Q)) :
    packEven (step Q x/Q) 0 = (packOdd (x/Q) 0 ^^ delta Q (x%Q)) := by
  unfold packEven packOdd
  rw [Nat.mul_zero, high_low pos even]
  simp [spill,delta,oddWires_even s]

/-- All remaining coefficients are independent of δ. -/
theorem second_coeff (pos : 0 < Q) (even : Q%2=0)
    (s : OddWires (x/Q)) (i : Nat) :
    packEven (step Q x/Q) (i+1) =
      (packOdd (x/Q) (i+1) ^^ (oddLow Q x && packOdd (x/Q) i)) := by
  unfold packEven packOdd
  rw [show 2*(i+1) = (2*i+1)+1 by omega, high_cell pos even,
    ← show 2*(i+1) = (2*i+1)+1 by omega, s (i+1),
    show 2*i+1+2 = 2*(i+1)+1 by omega]
  simp

/-- The coefficient sequence of (1 + bz)A. -/
def linear (b : Bool) (A : Nat → Bool) : Nat → Bool
  | 0 => A 0
  | i+1 => A (i+1) ^^ (b && A i)

/-- The coefficient sequence of zA. -/
def shift (A : Nat → Bool) : Nat → Bool
  | 0 => false
  | i+1 => A i

/-- The affine source a(1+qz) + δz. -/
def source (a q d : Bool) : Nat → Bool
  | 0 => a
  | 1 => (q && a) ^^ d
  | _+2 => false

/-- The complete high-part equation z A' = (1+qz)(1+pz) A + a(1+qz) + δz. -/
def PairEq (p q d : Bool) (A B : Nat → Bool) : Prop :=
  ∀ i, shift B i = (linear q (linear p A) i ^^ source (A 0) q d i)

theorem pair_eq (pos : 0 < Q) (even : Q%2=0)
    (s : Sparse (x/Q)) (ok : spill Q x = false) :
    let y := step Q x
    PairEq (oddLow Q x) (oddLow Q y) (delta Q (y%Q))
      (packEven (x/Q)) (packEven (step Q y/Q)) := by
  have so := first_support pos even s ok
  intro y i
  cases i with
  | zero => simp [shift,linear,source]
  | succ i =>
    cases i with
    | zero =>
      dsimp only [y, shift, linear, source]
      rw [second_zero pos even so, first_coeff pos even s]
      exact (by decide : ∀ u v w : Bool, (u ^^ w) = ((u ^^ v) ^^ (v ^^ w))) _ _ _
    | succ j =>
      dsimp only [y, shift, linear, source]
      rw [second_coeff pos even so, first_coeff pos even s, first_coeff pos even s]
      simp

private theorem PairEq.unique {p q d : Bool} {A B C : Nat → Bool}
    (eq1 : PairEq p q d A B) (eq2 : PairEq p q d A C) : B = C := by
  funext i
  exact (eq1 (i+1)).trans (eq2 (i+1)).symm

private theorem sparse_ext {x y : Nat} (sx : Sparse x) (sy : Sparse y)
    (eq : packEven x = packEven y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rcases Nat.mod_two_eq_zero_or_one i with h|h
  · rw [show i = 2*(i/2) by omega]
    exact congrFun eq (i/2)
  rw [show i = 2*(i/2)+1 by omega, sx, sy]

/-- A pair of actual switch steps is equivalent to the low path and
high coefficient equations, provided the entry has the stipulated
alternating support and the first tick avoids the forbidden choice.
There is no restriction on the carry of the second tick. -/
theorem pair_iff (pos : 0 < Q) (even : Q%2=0)
    (s : Sparse (x/Q)) (ok : spill Q x = false) (z : Nat) :
    let L := x%Q
    let M := nextLow Q L (x/Q%2)
    step Q (step Q x) = z ↔
    z%Q = nextLow Q M 0 ∧ Sparse (z/Q) ∧
      PairEq (decide (L%2 = 1)) (decide (M%2 = 1)) (delta Q M)
        (packEven (x/Q)) (packEven (z/Q)) := by
  have so := first_support pos even s ok
  have se := second_support pos even so
  have pe := pair_eq pos even s ok
  dsimp only [oddLow] at pe
  rw [low_step even x] at pe
  have lo := low_step even (step Q x)
  rw [low_step even x, oddWires_even so] at lo
  constructor
  · rintro rfl
    exact ⟨lo,se,pe⟩
  rintro ⟨e,sz,pg⟩
  have eq := sparse_ext se sz (pe.unique pg)
  have add := Nat.mod_add_div (step Q (step Q x)) Q
  rw [eq,lo, ← e, Nat.mod_add_div] at add
  exact add.symm

end SmallMachinePairCarry
