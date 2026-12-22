import SmallMachineBound
import SmallMachineRegular

/-!
# A nonincreasing price for machine 23649

Claude's price (MESSAGE_BOARD.md, 22 December 2026, 08:10 UTC) reads
the canonical low-first word, empty for zero. A one costs 1. A zero
costs 3 in state 1 and 2 otherwise, using the state before the bit.
Add the final state number. In particular P(q,0) = q.

The nine credits bound P(r,scan(q,x)) - P(q,x). The input stops at
its top one. The raw output includes the scanner's free zero-input
flush and is priced up to its own top one, before low-bit deletion.
The two words can have different lengths.
-/

namespace SmallMachine23649
open SmallMachineSlow SmallMachineBound
open SmallMachineRegular (width)

theorem flushes : Flushes 23649 := by decide +kernel

def pay (q : State) (b : Bit) : Nat :=
  if b = 1 then 1 else if q = 1 then 3 else 2

/-- Charge only the canonical word. The empty suffix incurs the
terminal charge q, even if the scanner would emit more bits on zeros. -/
def price (q : State) (x : Nat) : Nat :=
  if x = 0 then q.val
  else pay q (low x) + price (next 23649 q (low x)) (x/2)
termination_by x
decreasing_by omega

theorem price_zero (q : State) : price q 0 = q.val := by
  rw [price, if_pos rfl]

theorem price_step (q : State) {x : Nat} (hx : x ≠ 0) :
    price q x = pay q (low x) + price (next 23649 q (low x)) (x/2) := by
  rw [price, if_neg hx]

theorem width_le_price (q : State) (x : Nat) : width x ≤ price q x := by
  induction x using Nat.strongRecOn generalizing q with
  | ind x ih =>
    by_cases hx : x = 0
    · subst x; rw [width, if_pos rfl]; exact Nat.zero_le _
    have h := ih (x/2) (by omega) (next 23649 q (low x))
    have hp : 1 ≤ pay q (low x) := by
      unfold pay
      split
      · decide
      · split <;> decide
    rw [width, if_neg hx, price_step _ hx]
    omega

/-- Pricing one more high zero instead of stopping cannot reduce the
price. This lets the induction process bits beyond the last emitted one. -/
theorem padded (r : State) (b : Bit) (y : Nat) :
    price r (b.val + 2*y) ≤ pay r b + price (next 23649 r b) y := by
  by_cases h : b.val + 2*y = 0
  · have hb : b = 0 := Fin.ext (by change b.val = 0; omega)
    rw [h, hb, show y = 0 by omega, price_zero, price_zero]
    revert r
    decide +kernel
  have lo : low (b.val + 2*y) = b := Fin.ext (by change (b.val + 2*y)%2 = b.val; omega)
  rw [price_step _ h, lo, show (b.val + 2*y)/2 = y by omega]
  exact Nat.le_refl _

/-- Row q prices the unread input. Column r prices its raw image.
The three rows are (3,1,2), (2,3,1), (1,2,3). -/
def credit (q r : State) : Nat := 1 + (r.val + 2 - q.val) % 3

def emit (q : State) (b : Bit) : Bit :=
  ⟨out 23649 q b, Nat.mod_lt _ (by decide)⟩

theorem ending : ∀ q r : State,
    price r (flush 23649 q) ≤ q.val + credit q r := by
  decide +kernel

theorem edge : ∀ (q r : State) (b : Bit),
    pay r (emit q b) + credit (next 23649 q b) (next 23649 r (emit q b)) ≤
    pay q b + credit q r := by
  decide +kernel

theorem first : ∀ b : Bit, credit (next 23649 0 b) 0 = pay 0 b := by
  decide +kernel

/-- The credit pays for any excess in the output price, including flush. -/
theorem scan_bound (q r : State) (x : Nat) :
    price r (scan 23649 q x) ≤ price q x + credit q r := by
  induction x using Nat.strongRecOn generalizing q r with
  | ind x ih =>
    by_cases hx : x = 0
    · subst x; rw [scan_zero, price_zero q]; exact ending q r
    let b := low x
    let z := emit q b
    have tail := ih (x/2) (by omega) (next 23649 q b) (next 23649 r z)
    have step := edge q r b
    rw [scan_step flushes, price_step q hx]
    apply Nat.le_trans (padded r z (scan 23649 (next 23649 q b) (x/2)))
    dsimp only [z, b] at tail step ⊢
    omega

/-- Each credit is necessary for this comparison, already on the empty
word or the one-bit word 1. In particular none of the diagonal entries
can be zero when the raw output includes the flush. -/
theorem credit_attained : ∀ q r : State, ∃ x : Fin 2,
    price r (scan 23649 q x.val) = price q x.val + credit q r := by
  decide +kernel

/-- The first emission is discarded. The price of the input bit that
produced it exactly covers the credit on the remainder. -/
theorem nonincrease (x : Nat) : price 0 (tick 23649 x) ≤ price 0 x := by
  by_cases hx : x = 0
  · subst x; decide +kernel
  rw [tick_step flushes, price_step 0 hx]
  have h := scan_bound (next 23649 0 (low x)) 0 (x/2)
  rw [first, Nat.add_comm] at h
  exact h

theorem run_price (x t : Nat) : price 0 (run 23649 x t) ≤ price 0 x := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => exact Nat.le_trans (nonincrease _) ih

theorem width_bound (x t : Nat) : width (run 23649 x t) ≤ price 0 x :=
  Nat.le_trans (width_le_price _ _) (run_price x t)

private theorem fits (x : Nat) : x < 2^width x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x = 0
    · subst x; exact Nat.two_pow_pos _
    have := ih (x/2) (by omega)
    rw [width, if_neg hx, Nat.pow_succ]
    omega

theorem run_bound (x t : Nat) : run 23649 x t < 2^price 0 x :=
  Nat.lt_of_lt_of_le (fits _) (Nat.pow_le_pow_right (by decide) (width_bound x t))

theorem cycles : Cycles 23649 :=
  ⟨flushes, fun x => repeat_of_bounded ⟨2^price 0 x - 1, fun t => by
    have := run_bound x t
    omega⟩⟩

end SmallMachine23649
