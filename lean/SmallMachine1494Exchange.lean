import SmallMachineSlow

/-!
# Forced distinctions in low-first safety proofs for 1494

Formalization of the exchange argument in notes/1494-six-bit-pairs.md and
Claude's width and ceiling observation on the board (27 December, 13:55).
Exchanges are consequences of identifying two prefixes in a reader.
Only the tick edges are steps of the original machine.
-/

namespace SmallMachine1494Exchange
open SmallMachineSlow

/-- From seed x take any finite sequence of ticks and exchanges.
An exchange works in either direction and preserves the entire high word.
Prefixes a and b must fit the cut when applying the separation theorem. -/
inductive Reach (k a b x : Nat) : Nat → Prop where
  | refl : Reach k a b x x
  | tick {y} : Reach k a b x y → Reach k a b x (SmallMachineSlow.tick 1494 y)
  | swap {h} : Reach k a b x (a + 2^k * h) → Reach k a b x (b + 2^k * h)
  | swapBack {h} : Reach k a b x (b + 2^k * h) → Reach k a b x (a + 2^k * h)

variable {k a b x y z N M c d : Nat}

theorem Reach.trans (p : Reach k a b x y) (q : Reach k a b y z) : Reach k a b x z := by
  induction q with
  | refl => exact p
  | tick _ ih => exact ih.tick
  | swap _ ih => exact ih.swap
  | swapBack _ ih => exact ih.swapBack

/-- At cut one, choosing the next low bit leaves the high part unchanged. -/
theorem Reach.choose (p : Reach 1 0 1 x y) (eq : y / 2 = z / 2) : Reach 1 0 1 x z := by
  by_cases same : y = z
  · exact same ▸ p
  by_cases even : y % 2 = 0
  · rw [show y = 0 + 2^1 * (y / 2) by omega] at p
    rw [show z = 1 + 2^1 * (y / 2) by omega]
    exact p.swap
  · rw [show y = 1 + 2^1 * (y / 2) by omega] at p
    rw [show z = 0 + 2^1 * (y / 2) by omega]
    exact p.swapBack

/-- At cut k a deterministic reader factors through its state after the
k padded low bits. Give it the entire high word for free. A bounded reader
extends its final answer by rejection on high words that do not fit. -/
structure Reader (k : Nat) (Q : Type) where
  state : Nat → Q
  finish : Q → Nat → Prop

variable {Q : Type} {R : Reader k Q}

def Reader.Accepts (R : Reader k Q) (x : Nat) : Prop :=
  R.finish (R.state (x % 2^k)) (x / 2^k)

/-- Every successor is tested as a full integer, without truncation. -/
structure Reader.Safe (R : Reader k Q) (N c : Nat) : Prop where
  cut : k ≤ c
  starts : ∀ x, x < 2^N → R.Accepts x
  closed : ∀ x, R.Accepts x → R.Accepts (tick 1494 x)
  bound : ∀ x, R.Accepts x → x < 2^c

theorem Reader.at_cut (R : Reader k Q) (ha : a < 2^k) (h : Nat) :
    R.Accepts (a + 2^k * h) ↔ R.finish (R.state a) h := by
  rw [Accepts, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt ha, Nat.zero_add]

/-- Equal states force acceptance along the entire path, including any
repeated exchanges interspersed with ticks. -/
theorem Reach.accepted (p : Reach k a b x y) (ha : a < 2^k) (hb : b < 2^k)
    (safe : R.Safe N c) (hx : R.Accepts x) (eq : R.state a = R.state b) :
    R.Accepts y := by
  have same (h : Nat) : R.Accepts (a + 2^k * h) ↔ R.Accepts (b + 2^k * h) := by
    rw [R.at_cut ha, R.at_cut hb, eq]
  induction p with
  | refl => exact hx
  | tick _ ih => exact safe.closed _ ih
  | swap _ ih => exact (same _).mp ih
  | swapBack _ ih => exact (same _).mpr ih

/-- A single witness from below 2^N passing c bits forces separation at
every starting width M ≥ N and every ceiling d ≤ c that admits cut k.
The reader and its state type may depend on both M and d. -/
theorem Reach.forces (p : Reach k a b x y) (ha : a < 2^k) (hb : b < 2^k)
    (seed : x < 2^N) (overflow : 2^c ≤ y) (starts : N ≤ M) (ceiling : d ≤ c)
    (safe : R.Safe M d) : R.state a ≠ R.state b := by
  intro eq
  have hx := safe.starts x (Nat.lt_of_lt_of_le seed (Nat.pow_le_pow_right (by decide) starts))
  have hy := safe.bound y (p.accepted ha hb safe hx eq)
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide) ceiling) overflow) hy

/-- A different finite path from 2 may be used for each ceiling. -/
def Unbounded : Prop := ∀ c : Nat, ∃ y, Reach 1 0 1 2 y ∧ 2^c ≤ y

/-- Unbounded growth with the low bit free would force the reader to
remember parity at cut one, for every starting width containing seed 2. -/
theorem parity_forced {R : Reader 1 Q} (unbounded : Unbounded) (starts : 2 ≤ N)
    (safe : R.Safe N d) : R.state 0 ≠ R.state 1 := by
  obtain ⟨y, p, overflow⟩ := unbounded d
  exact p.forces (by decide) (by decide) (by decide) overflow starts (Nat.le_refl _) safe

end SmallMachine1494Exchange
