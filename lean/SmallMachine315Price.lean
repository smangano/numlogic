import SmallMachineBound
import SmallMachineRegular

/-!
# A price for machine 315 that never rises over two ticks

Found by exhaustive search over five-state priced automata (MESSAGE_BOARD.md,
22 December 2026, 09:58 UTC; `claude/automata/certs/315.json`).

Read the canonical low-first word of x with a five-state automaton that is
not the scanner. Each (state, bit) has a price of 1, 2 or 3 and ending in
state 2 costs 1 more. Then `price 0 (tick (tick x)) ≤ price 0 x` for every
x, and the price is at least the width. So every orbit is bounded.

The proof compares, for two scanner copies in series in states q1, q2,
the price from r of the raw double scan with the price from a of the
unread input. `credit` bounds the difference on the 38 joint states that
occur; 1000 marks the others. Raw output above its top one may be priced
(`padded`), which only weakens the bound that is proved.
-/

namespace SmallMachine315Price
open SmallMachineSlow SmallMachineBound
open SmallMachineRegular (width)

abbrev PState := Fin 5

theorem flushes : Flushes 315 := by decide +kernel

def stepTable : List Nat := [1,2, 3,0, 4,4, 1,0, 3,2]
def payTable : List Nat := [2,1, 1,2, 1,1, 3,1, 1,3]

def pnext (a : PState) (b : Bit) : PState :=
  ⟨stepTable.getD (2*a.val+b.val) 0 % 5, Nat.mod_lt _ (by decide)⟩

def pay (a : PState) (b : Bit) : Nat := payTable.getD (2*a.val+b.val) 0

def fin (a : PState) : Nat := if a = 2 then 1 else 0

/-- Price of the canonical word of x, read from automaton state a. -/
def price (a : PState) (x : Nat) : Nat :=
  if x = 0 then fin a
  else pay a (low x) + price (pnext a (low x)) (x/2)
termination_by x
decreasing_by omega

theorem price_zero (a : PState) : price a 0 = fin a := by
  rw [price, if_pos rfl]

theorem price_step (a : PState) {x : Nat} (hx : x ≠ 0) :
    price a x = pay a (low x) + price (pnext a (low x)) (x/2) := by
  rw [price, if_neg hx]

theorem pay_pos : ∀ (a : PState) (b : Bit), 1 ≤ pay a b := by decide +kernel

theorem width_le_price (a : PState) (x : Nat) : width x ≤ price a x := by
  induction x using Nat.strongRecOn generalizing a with
  | ind x ih =>
    by_cases hx : x = 0
    · subst x; rw [width, if_pos rfl]; exact Nat.zero_le _
    have h := ih (x/2) (by omega) (pnext a (low x))
    have hp := pay_pos a (low x)
    rw [width, if_neg hx, price_step _ hx]
    omega

theorem pad_zero : ∀ r : PState, fin r ≤ pay r 0 + fin (pnext r 0) := by decide +kernel

/-- Pricing one more high zero instead of stopping cannot reduce the price. -/
theorem padded (r : PState) (b : Bit) (y : Nat) :
    price r (b.val + 2*y) ≤ pay r b + price (pnext r b) y := by
  by_cases h : b.val + 2*y = 0
  · have hb : b = 0 := Fin.ext (by change b.val = 0; omega)
    rw [h, hb, show y = 0 by omega, price_zero, price_zero]
    exact pad_zero r
  have lo : low (b.val + 2*y) = b := Fin.ext (by change (b.val + 2*y)%2 = b.val; omega)
  rw [price_step _ h, lo, show (b.val + 2*y)/2 = y by omega]
  exact Nat.le_refl _

def emit (q : State) (b : Bit) : Bit :=
  ⟨out 315 q b, Nat.mod_lt _ (by decide)⟩

def creditTable : List Nat := [
  4,6,3,5,6,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,
  1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,2,4,1000,3,4,
  4,2,1000,5,2,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,
  1000,1000,1000,1000,1000,1000,4,1000,3,1000,1000,1000,1000,1000,1000,3,5,2,4,1000,1000,1000,1000,1000,1000,
  1000,1000,1000,1000,1000,6,4,5,7,4,1000,1000,1000,1000,1000,3,5,1000,4,5,1000,1000,1000,1000,1000,
  1000,1000,1000,1000,1000,1000,4,1000,7,4,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,
  1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,3,1000,2,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,
  1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,5,3,4,6,3,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,
  1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000]

/-- Index ((q1*3+q2)*5+a)*5+r. -/
def credit (q1 q2 : State) (a r : PState) : Nat :=
  creditTable.getD (((q1.val*3+q2.val)*5+a.val)*5+r.val) 1000

/-- The unread input is the single bit 1. -/
theorem end1 : ∀ (q1 q2 : State) (a r : PState), credit q1 q2 a r < 1000 →
    price r (scan 315 q2 (scan 315 q1 1)) ≤ pay a 1 + fin (pnext a 1) + credit q1 q2 a r := by
  decide +kernel

theorem edge : ∀ (q1 q2 : State) (a r : PState) (b : Bit), credit q1 q2 a r < 1000 →
    credit (next 315 q1 b) (next 315 q2 (emit q1 b)) (pnext a b)
        (pnext r (emit q2 (emit q1 b))) < 1000 ∧
    pay r (emit q2 (emit q1 b)) +
      credit (next 315 q1 b) (next 315 q2 (emit q1 b)) (pnext a b)
        (pnext r (emit q2 (emit q1 b))) ≤ pay a b + credit q1 q2 a r := by
  decide +kernel

/-- The credit pays for any excess in the price of the raw double scan. -/
theorem scan_bound (q1 q2 : State) (a r : PState) (x : Nat) (hx : x ≠ 0)
    (hc : credit q1 q2 a r < 1000) :
    price r (scan 315 q2 (scan 315 q1 x)) ≤ price a x + credit q1 q2 a r := by
  induction x using Nat.strongRecOn generalizing q1 q2 a r with
  | ind x ih =>
    by_cases hy : x/2 = 0
    · have h1 : x = 1 := by omega
      subst h1
      have e := end1 q1 q2 a r hc
      have p1 : price a 1 = pay a 1 + fin (pnext a 1) := by
        rw [price_step a (by decide), show low 1 = (1 : Bit) from rfl,
          show (1:Nat)/2 = 0 from rfl, price_zero]
      omega
    · obtain ⟨hc', step⟩ := edge q1 q2 a r (low x) hc
      have tail := ih (x/2) (by omega) (next 315 q1 (low x))
        (next 315 q2 (emit q1 (low x))) (pnext a (low x))
        (pnext r (emit q2 (emit q1 (low x)))) hy hc'
      have s1 : scan 315 q1 x =
          (emit q1 (low x)).val + 2 * scan 315 (next 315 q1 (low x)) (x/2) :=
        scan_step flushes q1 x
      have olt := (emit q1 (low x)).isLt
      have lo : low ((emit q1 (low x)).val + 2 * scan 315 (next 315 q1 (low x)) (x/2)) =
          emit q1 (low x) :=
        Fin.ext (by
          change ((emit q1 (low x)).val + 2 * scan 315 (next 315 q1 (low x)) (x/2)) % 2 =
            (emit q1 (low x)).val
          omega)
      have s2 : scan 315 q2 ((emit q1 (low x)).val + 2 * scan 315 (next 315 q1 (low x)) (x/2)) =
          (emit q2 (emit q1 (low x))).val +
            2 * scan 315 (next 315 q2 (emit q1 (low x)))
              (scan 315 (next 315 q1 (low x)) (x/2)) := by
        rw [scan_step flushes q2, lo,
          show ((emit q1 (low x)).val + 2 * scan 315 (next 315 q1 (low x)) (x/2))/2 =
            scan 315 (next 315 q1 (low x)) (x/2) by omega]
        rfl
      have pd := padded r (emit q2 (emit q1 (low x)))
        (scan 315 (next 315 q2 (emit q1 (low x))) (scan 315 (next 315 q1 (low x)) (x/2)))
      rw [s1, s2, price_step a hx]
      omega

/-- After the first two input bits both scanner copies have dropped their
first emission, and the rest of the double tick is a raw double scan. -/
theorem two_ticks (x : Nat) :
    tick 315 (tick 315 x) =
      scan 315 (next 315 0 (emit (next 315 0 (low x)) (low (x/2))))
        (scan 315 (next 315 (next 315 0 (low x)) (low (x/2))) (x/2/2)) := by
  have olt := (emit (next 315 0 (low x)) (low (x/2))).isLt
  have t1 : tick 315 x = (emit (next 315 0 (low x)) (low (x/2))).val +
      2 * scan 315 (next 315 (next 315 0 (low x)) (low (x/2))) (x/2/2) := by
    rw [tick_step flushes, scan_step flushes]
    rfl
  have lo : low ((emit (next 315 0 (low x)) (low (x/2))).val +
      2 * scan 315 (next 315 (next 315 0 (low x)) (low (x/2))) (x/2/2)) =
      emit (next 315 0 (low x)) (low (x/2)) :=
    Fin.ext (by
      change ((emit (next 315 0 (low x)) (low (x/2))).val +
        2 * scan 315 (next 315 (next 315 0 (low x)) (low (x/2))) (x/2/2)) % 2 =
        (emit (next 315 0 (low x)) (low (x/2))).val
      omega)
  rw [t1, tick_step flushes, lo,
    show ((emit (next 315 0 (low x)) (low (x/2))).val +
      2 * scan 315 (next 315 (next 315 0 (low x)) (low (x/2))) (x/2/2))/2 =
      scan 315 (next 315 (next 315 0 (low x)) (low (x/2))) (x/2/2) by omega]

/-- The prices of the first two input bits cover the credit that remains. -/
theorem first : ∀ b0 b1 : Bit,
    credit (next 315 (next 315 0 b0) b1) (next 315 0 (emit (next 315 0 b0) b1))
      (pnext (pnext 0 b0) b1) 0 < 1000 ∧
    credit (next 315 (next 315 0 b0) b1) (next 315 0 (emit (next 315 0 b0) b1))
      (pnext (pnext 0 b0) b1) 0 ≤ pay 0 b0 + pay (pnext 0 b0) b1 := by
  decide +kernel

theorem small : ∀ x : Fin 4, price 0 (tick 315 (tick 315 x.val)) ≤ price 0 x.val := by
  decide +kernel

/-- The price never rises over two ticks. -/
theorem nonincrease (x : Nat) : price 0 (tick 315 (tick 315 x)) ≤ price 0 x := by
  by_cases hs : x < 4
  · exact small ⟨x, hs⟩
  have hx : x ≠ 0 := by omega
  have hx2 : x/2 ≠ 0 := by omega
  have hx4 : x/2/2 ≠ 0 := by omega
  obtain ⟨hc, start⟩ := first (low x) (low (x/2))
  have h := scan_bound _ _ _ 0 (x/2/2) hx4 hc
  rw [two_ticks, price_step 0 hx, price_step _ hx2]
  omega

theorem even_price (x k : Nat) : price 0 (run 315 x (2*k)) ≤ price 0 x := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have h : run 315 x (2*(k+1)) = tick 315 (tick 315 (run 315 x (2*k))) := rfl
    rw [h]
    exact Nat.le_trans (nonincrease _) ih

theorem odd_price (x k : Nat) :
    price 0 (run 315 x (2*k+1)) ≤ price 0 (tick 315 x) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have h : run 315 x (2*(k+1)+1) = tick 315 (tick 315 (run 315 x (2*k+1))) := rfl
    rw [h]
    exact Nat.le_trans (nonincrease _) ih

theorem width_bound (x t : Nat) :
    width (run 315 x t) ≤ price 0 x + price 0 (tick 315 x) := by
  have hw := width_le_price 0 (run 315 x t)
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · have e : t = 2*(t/2) := by omega
    have := even_price x (t/2)
    rw [← e] at this
    omega
  · have e : t = 2*(t/2)+1 := by omega
    have := odd_price x (t/2)
    rw [← e] at this
    omega

private theorem fits (x : Nat) : x < 2^width x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x = 0
    · subst x; exact Nat.two_pow_pos _
    have := ih (x/2) (by omega)
    rw [width, if_neg hx, Nat.pow_succ]
    omega

/-- Every orbit of 315 stays below a bound computed from its first two values. -/
theorem run_bound (x t : Nat) :
    run 315 x t < 2^(price 0 x + price 0 (tick 315 x)) :=
  Nat.lt_of_lt_of_le (fits _) (Nat.pow_le_pow_right (by decide) (width_bound x t))

/-- Every input of machine 315 eventually repeats. -/
theorem cycles : Cycles 315 :=
  ⟨flushes, fun x => repeat_of_bounded ⟨2^(price 0 x + price 0 (tick 315 x)) - 1, fun t => by
    have := run_bound x t
    omega⟩⟩

end SmallMachine315Price
