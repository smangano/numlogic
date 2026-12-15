import BooleanStreams

/-!
# The shortcut Collatz circuit, from wires to carries

The odd circuit adds the stream, its left shift and a true carry-in.
Both branches discard the low output wire. The state of the adder is
the preceding input wire and one carry wire. The two mixed states
are interchangeable, leaving three cases. No stream is decoded.
-/

namespace BooleanMachine

inductive Carry | c0 | c1 | c2 deriving DecidableEq, Repr

def emit : Carry → Bool → Bool
  | .c0, b => b
  | .c1, b => !b
  | .c2, b => b

def next : Carry → Bool → Carry
  | .c0, false => .c0
  | .c0, true  => .c1
  | .c1, false => .c0
  | .c1, true  => .c2
  | .c2, false => .c1
  | .c2, true  => .c2

/-- Each output wire only needs a finite scan, even on infinite inputs. -/
def mul (c : Carry) (x : Bits) : Bits
  | 0 => emit c (x 0)
  | i+1 => mul (next c (x 0)) (tail x) i

@[simp] theorem mul_zero (c : Carry) (x : Bits) : mul c x 0 = emit c (x 0) := rfl
@[simp] theorem mul_succ (c : Carry) (x : Bits) (i : Nat) :
    mul c x (i+1) = mul (next c (x 0)) (tail x) i := rfl

theorem tail_mul (c : Carry) (x : Bits) :
    tail (mul c x) = mul (next c (x 0)) (tail x) := rfl

theorem mul_push (c : Carry) (b : Bool) (x : Bits) :
    mul c (push b x) = push (emit c b) (mul (next c b) x) := by
  funext i
  cases i <;> rfl

def collatz (x : Bits) : Bits := if x 0 then mul .c2 (tail x) else tail x

@[simp] theorem collatz_false (x : Bits) : collatz (push false x) = x := rfl
@[simp] theorem collatz_true (x : Bits) : collatz (push true x) = mul .c2 x := rfl

def one := push true zeros
def two := push false one
def HitsOne (x : Bits) : Prop := ∃ t, run collatz x t = one

@[simp] theorem mul_clear : mul .c0 zeros = zeros := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => exact ih

@[simp] theorem mul_single : mul .c1 zeros = one := by
  conv => lhs; arg 2; rw [← push_tail zeros]
  rw [mul_push]
  change push true (mul .c0 zeros) = _
  rw [mul_clear]
  rfl

@[simp] theorem mul_double : mul .c2 zeros = two := by
  conv => lhs; arg 2; rw [← push_tail zeros]
  rw [mul_push]
  change push false (mul .c1 zeros) = _
  rw [mul_single]
  rfl

@[simp] theorem collatz_zeros : collatz zeros = zeros := rfl
@[simp] theorem collatz_one : collatz one = two := mul_double
@[simp] theorem collatz_two : collatz two = one := rfl

/-- The all-true stream is another fixed point. It has no false tail. -/
@[simp] theorem collatz_ones : collatz ones = ones := by
  change mul .c2 ones = ones
  funext i
  induction i with
  | zero => rfl
  | succ i ih => exact ih

/-- Full adder with the same gates as fullAdd in InfiniteBooleanMachines.nb. -/
def carryGate (a b cin : Bool) := (a && b) || (cin && (a ^^ b))

/-- The adder emits one sum wire then moves to the next column. -/
def ripple (cin : Bool) (x y : Bits) : Bits
  | 0 => x 0 ^^ y 0 ^^ cin
  | i+1 => ripple (carryGate (x 0) (y 0) cin) (tail x) (tail y) i

def mergeWires : Bool → Bool → Carry
  | false, false => .c0
  | true,  true  => .c2
  | _,     _     => .c1

theorem ripple_eq_mul (prev cin : Bool) (x : Bits) :
    ripple cin x (push prev x) = mul (mergeWires prev cin) x := by
  funext i
  induction i generalizing prev cin x with
  | zero =>
    change (x 0 ^^ prev ^^ cin) = emit (mergeWires prev cin) (x 0)
    cases prev <;> cases cin <;> cases x 0 <;> rfl
  | succ i ih =>
    change ripple (carryGate (x 0) prev cin) (tail x) x i =
      mul (next (mergeWires prev cin) (x 0)) (tail x) i
    have eq := ih (x 0) (carryGate (x 0) prev cin) (tail x)
    rw [push_tail] at eq
    rw [eq]
    have h : mergeWires (x 0) (carryGate (x 0) prev cin) =
        next (mergeWires prev cin) (x 0) := by
      cases prev <;> cases cin <;> cases x 0 <;> rfl
    rw [h]

/-- The low input wire selects the branch anew at every tick.
The odd branch includes the add-one wire as its initial carry. -/
def gates (x : Bits) : Bits :=
  if x 0 then tail (ripple true x (push false x)) else tail x

theorem gates_eq_collatz : gates = collatz := by
  funext x
  unfold gates collatz
  rw [ripple_eq_mul, tail_mul]
  cases x 0 <;> rfl

theorem collatz_low (x : Bits) : collatz x 0 = x 1 := by
  unfold collatz
  cases x 0 <;> rfl

/-- A zero tail clears the remaining carry after at most two wires. -/
theorem mul_flush (c : Carry) : tail (tail (mul c zeros)) = zeros := by
  cases c <;> rw [tail_mul, tail_mul] <;> exact mul_clear

theorem FiniteInput.mul {x : Bits} (hx : FiniteInput x) (c : Carry) :
    FiniteInput (BooleanMachine.mul c x) := by
  obtain ⟨k,h⟩ := hx
  induction k generalizing x c with
  | zero =>
    have e : x = zeros := funext fun i => h i (Nat.zero_le i)
    subst x
    exact ⟨2, fun i hi => by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [Nat.add_comm]
      exact congrFun (mul_flush c) j⟩
  | succ k ih =>
    have g := ih (x := BooleanMachine.tail x) (next c (x 0))
      (fun i hi => h (i+1) (Nat.succ_le_succ hi))
    rw [← push_tail (BooleanMachine.mul c x)]
    exact g.push _

theorem FiniteInput.collatz {x : Bits} (hx : FiniteInput x) :
    FiniteInput (BooleanMachine.collatz x) := by
  unfold BooleanMachine.collatz
  split
  · exact hx.tail.mul .c2
  · exact hx.tail

theorem FiniteInput.orbit {x : Bits} (hx : FiniteInput x) (t : Nat) :
    FiniteInput (run BooleanMachine.collatz x t) := by
  induction t generalizing x with
  | zero => exact hx
  | succ t ih => exact ih hx.collatz

/-- With a nonempty carry, emitting only false wires would require
the carry to remain nonempty forever. Finite inputs prevent that. -/
theorem live_mul {x : Bits} (hx : FiniteInput x) {c : Carry} (hc : c ≠ .c0) :
    Live (mul c x) := by
  obtain ⟨k,h⟩ := hx
  induction k generalizing c x with
  | zero =>
    have e : x = zeros := funext fun i => h i (Nat.zero_le i)
    subst x
    cases c with
    | c0 => contradiction
    | c1 => exact ⟨0,rfl⟩
    | c2 => exact ⟨1,rfl⟩
  | succ k ih =>
    by_cases onwire : emit c (x 0) = true
    · exact ⟨0,onwire⟩
    have ne : next c (x 0) ≠ .c0 := by
      revert hc onwire
      cases c <;> cases x 0 <;> decide
    obtain ⟨i,hi⟩ := ih (x := tail x) ne (fun i hi => h (i+1) (Nat.succ_le_succ hi))
    exact ⟨i+1,hi⟩

theorem Live.collatz {x : Bits} (hx : Live x) (hf : FiniteInput x) :
    Live (BooleanMachine.collatz x) := by
  unfold BooleanMachine.collatz
  split
  · exact live_mul hf.tail (by decide)
  · rename_i e
    obtain ⟨i,h⟩ := hx
    cases i with
    | zero => contradiction
    | succ i => exact ⟨i,h⟩

theorem Live.orbit {x : Bits} (hx : Live x) (hf : FiniteInput x) (t : Nat) :
    Live (run BooleanMachine.collatz x t) := by
  induction t generalizing x with
  | zero => exact hx
  | succ t ih => exact ih (hx.collatz hf) hf.collatz

/-! ## The notebook's three nested additions

Here padding is implicit in the streams. The selector is bound to the
current low wire, including when this machine is fed its own output.
-/

theorem ripple_swap (cin : Bool) (x y : Bits) :
    ripple cin x y = ripple cin y x := by
  funext i
  induction i generalizing cin x y with
  | zero => simp [ripple, Bool.xor_comm (x 0) (y 0)]
  | succ i ih =>
    rw [ripple, ripple, ih]
    have comm : carryGate (x 0) (y 0) cin = carryGate (y 0) (x 0) cin := by
      cases x 0 <;> cases y 0 <;> cases cin <;> rfl
    rw [comm]

private theorem same_wires (cin : Bool) (x : Bits) :
    ripple cin x x = push cin x := by
  funext i
  induction i generalizing cin x with
  | zero => simp [ripple]
  | succ i ih =>
    rw [ripple,ih]
    have gate : carryGate (x 0) (x 0) cin = x 0 := by
      cases x 0 <;> cases cin <;> rfl
    rw [gate,push_tail]
    rfl

theorem add_one_wire (x : Bits) :
    ripple false x one = ripple true x zeros := by
  funext i
  cases i with
  | zero => cases h : x 0 <;> simp [ripple,h,one,zeros]
  | succ i =>
    rw [ripple,ripple]
    have gate : carryGate (x 0) (one 0) false = carryGate (x 0) (zeros 0) true := by
      cases x 0 <;> rfl
    rw [gate]
    rfl

/-- The two successive adders cannot both propagate a carry from
the same column when their two carry inputs are mutually exclusive. -/
private theorem fuse_carries (x y : Bits) (u v : Bool) (disjoint : (u && v) = false) :
    ripple u (ripple v x y) zeros = ripple (u || v) x y := by
  funext i
  induction i generalizing x y u v with
  | zero =>
    simp only [ripple, zeros]
    revert disjoint
    cases u <;> cases v <;> cases x 0 <;> cases y 0 <;> decide
  | succ i ih =>
    let a := carryGate (x 0 ^^ y 0 ^^ v) false u
    let b := carryGate (x 0) (y 0) v
    have h : (a && b) = false ∧ (a || b) = carryGate (x 0) (y 0) (u || v) := by
      unfold a b
      revert disjoint
      cases u <;> cases v <;> cases x 0 <;> cases y 0 <;> decide
    change ripple a (ripple b (tail x) (tail y)) zeros i =
      ripple (carryGate (x 0) (y 0) (u || v)) (tail x) (tail y) i
    rw [ih _ _ a b h.1,h.2]

/-- Full-width nested ripple sums, branch shifts and per-wire selection. -/
def notebook (x : Bits) : Bits :=
  let odd := tail (ripple false (ripple false (ripple false x x) x) one)
  fun i => (x 0 && odd i) || (!x 0 && tail x i)

theorem notebook_eq_collatz : notebook = collatz := by
  rw [← gates_eq_collatz]
  funext x i
  dsimp only [notebook,gates]
  rw [same_wires, add_one_wire, fuse_carries _ _ _ _ rfl, ripple_swap _ (push false x) x]
  cases x 0 <;> simp

end BooleanMachine
