import SmallMachine1494Reserve

/-!
# A counterexample to the frozen evolved2 horizon for 1494

The formula is transcribed from `results/1494-search/fit.json`. The
14-move lookup table below is an input to the definition. The proof
checks the formula and its failure, independently of how it was learned.
-/

namespace SmallMachine1494ClockFailure
open SmallMachineSlow SmallMachine1494Top SmallMachine1494Reserve

def witness : Nat := 2369606412486123963218749919372404518867140368

/-- Sorted pairs from cycle_tables(list(rings(train_cycles())), 14)[2]
in experiments/SmallMachine1494Search.py. -/
def fees : List (Nat × Nat) :=
  [(1911, 0), (3515, 0), (3548, 0), (3822, 2), (6583, 0), (7021, 0),
   (7031, 2), (7097, 2), (7099, 2), (7287, 1), (7389, 1), (7579, 1),
   (7623, 2), (7629, 2), (7641, 2), (7644, 3), (7645, 4), (9147, 1),
   (9949, 1), (9966, 1), (11483, 1), (11702, 1), (11741, 3), (11835, 2),
   (11886, 2), (11981, 2), (12003, 3), (12006, 3), (12012, 3), (12014, 4),
   (12765, 2), (13166, 2), (13175, 2), (13933, 2), (14043, 2), (14062, 4),
   (14109, 3), (14135, 3), (14182, 3), (14193, 4), (14195, 4), (14198, 4),
   (14199, 5), (14574, 3), (14779, 3), (15158, 3), (15246, 4), (15259, 4),
   (15283, 4), (15288, 5), (15291, 6)]

/-- First decision in the high bit, one for a gain and zero otherwise. -/
def code (x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => 2 * code x i +
      if width (run 1494 x (i+1)) > width (run 1494 x i) then 1 else 0

private def pop : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x%2 + pop n (x/2)

private def zeros : Nat → Nat → Nat → Nat
  | 0, _, current => current
  | n+1, x, current =>
    if x%2 = 0 then zeros n (x/2) (current+1)
    else max current (zeros n (x/2) 0)

private def bottom (x : Nat) : Nat → Nat
  | 0 => width x
  | i+1 => min (bottom x i) (width (run 1494 x (i+1)))

/-- The Python feature word is canonical binary, including "0" at zero.
Use signed arithmetic for the comparisons and for the five gated terms. -/
def evolved2 (x : Nat) : Nat :=
  let w := max 1 (width x)
  let peak16 : Int := (envelope x 16 : Int) - w
  let valley16 : Int := (bottom x 16 : Int) - w
  let span16 := peak16 - valley16
  let gain4 : Int := (width (run 1494 x 4) : Int) - w
  let bandOnes := pop (min 13 (w-61)) (x >>> (w-74))
  let top4 := 16*x / 2^w
  let changes : Int := (pop w (x ^^^ (x >>> 1)) : Int) - 1
  let longestZeros := zeros w x 0
  let fee := fees.lookup (code x 14)
  let score : Int := 246
    - (if span16 > valley16 then 2*peak16 else 0)
    - (if (top4 : Int) > gain4 then bandOnes else 0)
    - (if bandOnes > x%2 then top4 else 0)
    - (if changes > (longestZeros : Int) then w else 0)
    + (if fee.isSome && decide (pop w x > fee.getD 0) then 8 else 0)
  max 16 score.toNat

theorem replay : evolved2 witness = 73 ∧ code witness 14 = 5870 ∧
    fees.lookup 5870 = none ∧ envelope witness 75 = 157 ∧
    width (run 1494 witness 76) = 158 ∧ envelope witness 73 = 157 ∧
    evolved2 (tick 1494 witness) = 82 ∧
    envelope (tick 1494 witness) 82 = 158 := by decide +kernel

private theorem higher {H : Nat → Nat} (short : H witness < 76) :
    ∀ i ≤ H witness, width (run 1494 witness i) < width (run 1494 witness 76) := by
  obtain ⟨_, _, _, prior, peak, _⟩ := replay
  intro i hi
  have limit := (envelope_le_iff witness 75 _).mp (Nat.le_refl _) i (by omega)
  omega

/-- Any successful peak envelope has to include at least tick 76 on this row. -/
theorem required {H : Nat → Nat}
    (step : ∀ x, envelope (tick 1494 x) (H (tick 1494 x)) ≤ envelope x (H x)) :
    76 ≤ H witness := by
  exact Nat.le_of_not_gt (fun short => adaptive_failure H (higher short) step)

/-- Here the learned horizon already fails on the very first transition. -/
theorem first_step :
    envelope witness (evolved2 witness) <
    envelope (tick 1494 witness) (evolved2 (tick 1494 witness)) := by
  obtain ⟨h, _, _, _, _, old, h', new⟩ := replay
  rw [h, old, h', new]
  decide

theorem evolved2_fails :
    ¬ ∀ x, envelope (tick 1494 x) (evolved2 (tick 1494 x)) ≤ envelope x (evolved2 x) :=
  fun step => Nat.not_le.mpr first_step (step witness)

end SmallMachine1494ClockFailure
