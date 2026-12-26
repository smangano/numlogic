import SmallMachine1494BoundaryWitness

/-!
# Replaying the 72-tick splice for 1494

The width-20, separate-height search in SmallMachine1494BoundaryCover.cpp
reports a bottom at height 96. Replay that word with the actual column
rule, including the seam from tick 71 to tick 0. The word is still not
48-periodic at height 96, excluding all earlier matches to B as well.
Membership in the search graph is a separate computational check.
-/

namespace SmallMachine1494BoundaryReplay
open SmallMachine1494BoundaryInvariant
open SmallMachine1494BoundaryWitness (B B_repeats)
open ScannerDuality (steps)
open SmallMachineSlow (Bit State)

/-- The emitted bit, and masks for entering in states 1 and 2.
Each natural packs 72 ticks with tick 0 in its least significant bit. -/
structure Packed where
  e : Nat
  b : Nat
  c : Nat

private def state (b c : Bool) : State := if b then 1 else if c then 2 else 0
private def bit (e : Bool) : Bit := if e then 1 else 0

def read (w : Packed) : Column := fun t =>
  let i := t % 72
  (state (w.b.testBit i) (w.c.testBit i), bit (w.e.testBit i))

private def rotate (x : Nat) := ((x >>> 1) % 2^71) ||| ((x % 2) <<< 71)

private theorem rotate_bit (x t : Nat) :
    (rotate x).testBit (t%72) = x.testBit ((t+1)%72) := by
  rw [rotate, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft]
  by_cases h : t%72 < 71
  · simp [h, show ¬ t%72 ≥ 71 by omega, show (t+1)%72 = 1 + t%72 by omega]
  · rw [show t%72 = 71 by omega, show (t+1)%72 = 0 by omega]
    simp [show x%2 = x%2^1 by rfl]

/-- Simultaneous update of all phases. A 1-emission advances the
state cyclically, a 0-emission resets it. -/
def advance (w : Packed) : Packed :=
  let f := w.b ||| w.c
  ⟨rotate (w.e ^^^ f), w.e ^^^ (w.e &&& f), w.e &&& w.b⟩

private theorem decode_bits : ∀ b c e : Bool,
    bit (e ^^ (b || c)) = decode (state b c,bit e) := by decide +kernel

private theorem next_bits : ∀ b c e : Bool,
    state (e ^^ (e && (b || c))) (e && b) =
      M.next (state b c) (decode (state b c,bit e)) := by decide +kernel

theorem advance_correct (w : Packed) : read (advance w) = up (read w) := by
  funext t
  simp only [read,advance,up,rotate_bit,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
  exact Prod.ext (next_bits _ _ _) (decode_bits _ _ _)

theorem replay (w : Packed) (h : Nat) : read (steps advance w h) = steps up (read w) h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [steps,advance_correct,ih,steps]

/-- Tick order, starting at phase zero:
100010100001010100100100001100111111100101111100011001001101110010110101 -/
def splice : Packed := ⟨0xad3b263e9fcc24a851,0,0⟩

theorem splice_legal : Legal (read splice) := by
  intro t
  simp [read,splice,state]

theorem splice_repeats : Repeats (read splice) 72 := by
  intro t
  simp only [read,Nat.add_mod_right]

theorem splice_cyclic : Cyclic (read splice) := ⟨72,by decide,splice_repeats⟩

/-- At height 96 the codes at ticks 0, 24 and 48 are 4, 1 and 2. -/
theorem at96 :
    steps up (read splice) 96 0 = (2,0) ∧
    steps up (read splice) 96 24 = (0,1) ∧
    steps up (read splice) 96 48 = (1,0) := by
  rw [← replay]
  decide +kernel

theorem discrepancy : ¬ Repeats (steps up (read splice) 96) 48 := by
  intro rep
  have ne : (1 : State) ≠ 2 := by decide
  exact ne (congrArg Prod.fst (at96.2.2.symm.trans ((rep 0).trans at96.1)))

theorem no_return {h : Nat} (le : h ≤ 96) : ¬ Repeats (steps up (read splice) h) 48 := by
  intro rep
  apply discrepancy
  generalize 96 = n at le ⊢
  induction le with
  | refl => exact rep
  | step _ ih => exact ih.upward

theorem splice_bad : ¬ Repeats (read splice) 48 := no_return (h := 0) (by decide)

theorem no_match {h : Nat} (le : h ≤ 96) (phase : Nat) :
    steps up (read splice) h ≠ fun t => B (phase + t) := by
  intro eq
  apply no_return le
  rw [eq]
  intro t
  change B (phase + (t+48)) = B (phase+t)
  rw [show phase + (t+48) = phase+t+24+24 by omega, B_repeats, B_repeats]

theorem miss96 : steps up (read splice) 96 ≠ B := by
  simpa using no_match (Nat.le_refl 96) 0

end SmallMachine1494BoundaryReplay
