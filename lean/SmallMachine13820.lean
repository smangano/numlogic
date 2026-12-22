import SmallMachineBound
import SmallMachinePump
import SmallMachineRegular

/-!
# Reading runs of ones on table 13820

Claude's table reading (MESSAGE_BOARD.md, 22 December 2026, 08:10 UTC).
Words are read from the low end. A one is copied. State 1 waits through
any number of ones, then replaces the next zero by a one. The high
zero-input flush counts as part of the raw output.
-/

namespace SmallMachine13820
open SmallMachineSlow

theorem flushes : Flushes 13820 := by decide +kernel

/-- Add n ones at the low end of the word x. -/
def ones : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => 1 + 2 * ones n x

theorem ones_add (a b x : Nat) : ones (a+b) x = ones a (ones b x) := by
  induction a with
  | zero => rw [Nat.zero_add, ones]
  | succ a ih => rw [Nat.succ_add, ones, ih, ones]

theorem ones_snoc (a x : Nat) : ones a (1+2*x) = ones (a+1) x :=
  (ones_add a 1 x).symm

/-- Reading ones alternates states 0 and 2. State 1 stays put. -/
def turn (q : State) (n : Nat) : State :=
  if n%2 = 0 then q else next 13820 q 1

theorem scan_ones (q : State) (a x : Nat) :
    scan 13820 q (ones a x) = ones a (scan 13820 (turn q a) x) := by
  induction a generalizing q with
  | zero => rfl
  | succ a ih =>
    have swap : ∀ q : State, next 13820 (next 13820 q 1) 1 = q := by decide +kernel
    have rot : turn (next 13820 q 1) a = turn q (a+1) := by
      unfold turn
      split
      · rw [if_neg (by omega)]
      · rw [if_pos (by omega), swap]
    have copy : ∀ q : State, out 13820 q 1 = 1 := by decide +kernel
    rw [ones, scan_step flushes, show low (1 + 2*ones a x) = 1 from
      Fin.ext (by change (1 + 2*ones a x)%2 = 1; omega),
      show (1 + 2*ones a x)/2 = ones a x by omega, copy, ih, rot, ones]

theorem zero_bit (q : State) (x : Nat) : scan 13820 q (2*x) =
    out 13820 q 0 + 2 * scan 13820 (next 13820 q 0) x := by
  rw [scan_step flushes, show low (2*x) = 0 from Fin.ext (by change 2*x%2 = 0; omega),
    show 2*x/2 = x by omega]

theorem zeroA (x : Nat) : scan 13820 0 (2*x) = 2 * scan 13820 1 x := by
  rw [zero_bit]; change 0 + _ = _; rw [Nat.zero_add]; rfl

theorem zeroB (x : Nat) : scan 13820 1 (2*x) = 1 + 2 * scan 13820 2 x := zero_bit 1 x

theorem zeroC (x : Nat) : scan 13820 2 (2*x) = 2 * scan 13820 2 x := by
  rw [zero_bit]; change 0 + _ = _; rw [Nat.zero_add]; rfl

theorem finish : scan 13820 0 0 = 2 ∧ scan 13820 1 0 = 1 ∧ scan 13820 2 0 = 0 := by
  decide +kernel

/-- The first zero survives and the second becomes a one, however
many ones intervene. The remaining input is processed from state 2. -/
theorem replace_second (n x : Nat) :
    scan 13820 0 (2 * ones n (2*x)) =
      2 * ones (n+1) (scan 13820 2 x) := by
  have h : turn 1 n = 1 := by unfold turn; split <;> rfl
  rw [zeroA, scan_ones, h, zeroB, ones_snoc]

def M (n : Nat) := ones n 0
def W (a c : Nat) := ones a (2 * M c)
def D (a b c : Nat) := ones a (2 * W b c)

/-- An odd number of ones between the two possible zeros. A zero above the
highest one has no numerical effect, so we allow empty final runs. -/
inductive Sparse : Nat → Prop where
  | bare (n : Nat) : Sparse (M n)
  | single (a c : Nat) : Sparse (W a c)
  | double (a b c : Nat) (hb : b%2 = 1) : Sparse (D a b c)

end SmallMachine13820
