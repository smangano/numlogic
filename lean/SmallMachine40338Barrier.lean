import SmallMachine40338Prefix

/-!
# The first frozen zero of a 40338 remainder

Number the cells from zero, low end first. A frozen position is a
position of odd index after adding the current phase. The first zero
at such a position is the barrier. We include padding above the top.
-/

namespace SmallMachine40338
open SmallMachineSlow
open SmallMachine13814 (flushes)
open SmallMachine13814.Sync (after)

def wire (p : Pair) (j : Nat) : Bit := low (p.2 / 2^j)
def atCell (p : Pair) (j : Nat) : State := after j (scanner p.1) p.2

def Frozen (p : Pair) (j : Nat) : Prop := (p.1.val+j)%2 = 1

def Barrier (p : Pair) (b : Nat) : Prop :=
  Frozen p b ∧ wire p b = 0 ∧ ∀ j < b, Frozen p j → wire p j = 1

def Wall (p : Pair) (b : Nat) : Prop := 0 < p.2 / 2^b

theorem frozen_step (p : Pair) (j : Nat) : Frozen (step p) j ↔ Frozen p (j+1) := by
  change ((p.1.val+1)%2+j)%2 = 1 ↔ (p.1.val+(j+1))%2 = 1
  omega

theorem frozen_succ (p : Pair) (j : Nat) : Frozen p (j+1) ↔ ¬ Frozen p j := by
  unfold Frozen
  omega

private theorem after_succ (s : State) (x j : Nat) :
    after (j+1) s x = next 13814 (after j s x) (low (x / 2^j)) := by
  induction j generalizing s x with
  | zero => simp [after]
  | succ j ih =>
    rw [after, ih, Nat.div_div_eq_div_mul, after, Nat.pow_succ']

theorem atCell_succ (p : Pair) (j : Nat) :
    atCell p (j+1) = next 13814 (atCell p j) (wire p j) :=
  after_succ ..

private theorem scan_at (s : State) (x j : Nat) :
    scan 13814 s x / 2^j = scan 13814 (after j s x) (x/2^j) := by
  induction j generalizing s x with
  | zero => simp [after]
  | succ j ih =>
    have b : out 13814 s (low x) < 2 := Nat.mod_lt _ (by decide)
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul x,
      scan_step flushes s x, show (out 13814 s (low x) +
        2 * scan 13814 (next 13814 s (low x)) (x/2))/2 =
          scan 13814 (next 13814 s (low x)) (x/2) by omega, ih, after]

theorem scan_suffix_step (p : Pair) (j : Nat) :
    (step p).2 / 2^j = scan 13814 (atCell p (j+1)) (p.2 / 2^(j+1)) := by
  have e := scan_at (scanner p.1) p.2 (j+1)
  rw [raw_G, Nat.pow_succ', ← Nat.div_div_eq_div_mul] at e
  have sm := (show ∀ i : Phase, (scanner i).val < 2 by decide) p.1
  rw [show ((scanner p.1).val + 2 * G p.1 p.2)/2 = G p.1 p.2 by omega] at e
  rw [Nat.pow_succ']
  exact e

theorem wire_step (p : Pair) (j : Nat) :
    (wire (step p) j).val = out 13814 (atCell p (j+1)) (wire p (j+1)) := by
  change (step p).2 / 2^j % 2 = _
  rw [scan_suffix_step, scan_step flushes]
  unfold atCell wire
  have b : out 13814 (after (j+1) (scanner p.1) p.2) (low (p.2 / 2^(j+1))) < 2 :=
    Nat.mod_lt _ (by decide)
  omega

/-- The three scan states alternate between two overlapping pairs
until the first frozen zero is read. -/
theorem cell_states {p : Pair} {b j : Nat} (hb : Barrier p b) (hj : j ≤ b) :
    (Frozen p j → atCell p j = 1 ∨ atCell p j = 2) ∧
    (¬ Frozen p j → atCell p j = 0 ∨ atCell p j = 1) := by
  induction j with
  | zero =>
    have h : ∀ i : Phase, (i.val%2 = 1 → scanner i = 1 ∨ scanner i = 2) ∧
        (i.val%2 ≠ 1 → scanner i = 0 ∨ scanner i = 1) := by decide
    exact h p.1
  | succ j ih =>
    obtain ⟨f,a⟩ := ih (by omega)
    rw [frozen_succ, atCell_succ]
    constructor
    · intro h
      have table : ∀ s : State, ∀ z : Bit, s = 0 ∨ s = 1 →
          next 13814 s z = 1 ∨ next 13814 s z = 2 := by decide
      exact table _ _ (a h)
    · intro h
      have z := Classical.byContradiction h
      rw [hb.2.2 j (by omega) z]
      rcases f z with e|e <;> rw [e] <;> decide

end SmallMachine40338
