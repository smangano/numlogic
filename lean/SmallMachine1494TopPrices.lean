import SmallMachine1494Top

/-!
# No price ignoring positions 62–74 from the high end for 1494

An 18-tick climb gains three bits while preserving the highest 61.
Insert d+1 low zeros under each source *separately*. Each resulting
successor agrees with the next padded source in width and both ends.
Numbering bits from the highest as position 1, possible differences are
confined to positions 62 through 74. Repeating the comparison forces a
bounded price on rows of arbitrarily large width, without claiming that
one actual orbit reaches all those widths.
-/

namespace SmallMachine1494TopPrices
open SmallMachineSlow SmallMachine1494Top

/-- Keep the entire row when it is shorter than 61 bits. -/
def high (x : Nat) := x / 2^(width x - 61)

/-- No restriction on how the three observations are combined. -/
def ReadsEnds {α : Type} (P : Nat → α) (lowBits : Nat) : Prop :=
  ∀ x y, width x = width y → high x = high y →
    x % 2^lowBits = y % 2^lowBits → P x = P y

/-- Read everything outside positions 62 through 74 (highest bit = 1st).
The extra lowBits allowance even permits looking inside this band on short rows. -/
def ReadsOutside {α : Type} (P : Nat → α) (lowBits : Nat) : Prop :=
  ∀ x y, width x = width y → high x = high y →
    x % 2^(max lowBits (width x - 74)) = y % 2^(max lowBits (width x - 74)) → P x = P y

theorem ReadsEnds.outside {α : Type} {P : Nat → α} {l : Nat}
    (obs : ReadsEnds P l) : ReadsOutside P l := by
  intro x y w h eq
  apply obs x y w h
  have dvd : 2^l ∣ 2^(max l (width x - 74)) := Nat.pow_dvd_pow _ (Nat.le_max_left _ _)
  rw [← Nat.mod_mod_of_dvd x dvd, eq, Nat.mod_mod_of_dvd y dvd]

/-- Adding d low zeros to a positive input adds exactly d bits. -/
theorem width_scale {x : Nat} (hx : 0 < x) (d : Nat) :
    width (2^d * x) = d + width x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ', Nat.mul_assoc]
    have pos : 0 < 2^d * x := Nat.mul_pos (Nat.two_pow_pos _) hx
    rw [width_step (show 2 * (2^d * x) ≠ 0 by omega),
      Nat.mul_div_cancel_left _ (by decide : 0 < 2), ih]
    omega

private theorem high_scale {x : Nat} (hx : 61 ≤ width x) (d : Nat) :
    high (2^d * x) = high x := by
  have pos : 0 < x := Nat.pos_of_ne_zero (by intro e; simp [e] at hx)
  rw [high, width_scale pos, show d + width x - 61 = d + (width x - 61) by omega,
    Nat.pow_add, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]
  rfl

private theorem low_scale {l d : Nat} (h : l ≤ d) (x : Nat) :
    (2^d * x) % 2^l = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 h) x)

private theorem price_scale {α : Type} {P : Nat → α} {l x y d : Nat}
    (obs : ReadsOutside P l) (hd : l ≤ d) (small : width x ≤ 74)
    (wide : 61 ≤ width x) (w : width x = width y) (same : high x = high y) :
    P (2^d * x) = P (2^d * y) := by
  have wx : 0 < x := Nat.pos_of_ne_zero (by intro e; simp [e] at wide)
  have wy : 0 < y := Nat.pos_of_ne_zero (by intro e; simp [e] at w; omega)
  apply obs
  · rw [width_scale wx, width_scale wy, w]
  · rw [high_scale wide, high_scale (show 61 ≤ width y by omega), same]
  · have fits : max l (width (2^d * x) - 74) ≤ d := by
      rw [width_scale wx]
      omega
    rw [low_scale fits, low_scale fits]

private theorem raw_scale (x d : Nat) :
    scan 1494 0 (2^d * x) = 2^d * scan 1494 0 x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ', Nat.mul_assoc, Nat.mul_assoc,
      scan_step (by decide +kernel : Flushes 1494)]
    have bit (z : Nat) : low (2 * z) = 0 := Fin.ext (by simp [low])
    rw [bit, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      show next 1494 0 0 = 0 by rfl, show out 1494 0 0 = 0 by rfl, Nat.zero_add, ih]

/-- A tick removes one low zero and scans the unpadded portion. -/
theorem tick_scale (x d : Nat) :
    tick 1494 (2^(d+1) * x) = 2^d * scan 1494 0 x := by
  rw [tick, raw_scale, Nat.pow_succ', Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- A row taken from tick 82 of the width-57 witness in qwidth-1494.log.
The proof begins here and recomputes every transition it uses. -/
def startRow : Nat := 1075721467072150707008

/-- A path from x to a row matching the width and high bits of goal.
At each edge, check the full scan and the doubled next row before padding. -/
private def check (goal : Nat) : Nat → Nat → Bool
  | 0, x => decide (61 ≤ width x ∧ width x ≤ 74 ∧ width x = width goal ∧ high x = high goal)
  | t+1, x =>
    let z := scan 1494 0 x
    let y := z / 2
    decide (0 < x ∧ 61 ≤ width z ∧ width z ≤ 74 ∧ width z = width (2*y) ∧ high z = high (2*y))
      && check goal t y

set_option maxHeartbeats 2000000 in
private theorem climb : check (2^3 * startRow) 18 startRow = true := by decide +kernel

variable {α : Type} [LE α] [Std.IsPreorder α]
variable {P : Nat → α} {l cutoff : Nat}

private theorem check_sound (obs : ReadsOutside P l)
    (step : ∀ x, cutoff ≤ width x → P (tick 1494 x) ≤ P x)
    {d goal : Nat} (hl : l ≤ d) (hc : cutoff ≤ d)
    {t x : Nat} (ok : check goal t x = true) :
    P (2^(d+1) * goal) ≤ P (2^(d+1) * x) := by
  induction t generalizing x with
  | zero =>
    rw [check, decide_eq_true_eq] at ok
    rw [price_scale obs (show l ≤ d + 1 by omega) ok.2.1 ok.1 ok.2.2.1 ok.2.2.2]
    exact Std.IsPreorder.le_refl _
  | succ t ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨pos,wide,small,w,same⟩, tail⟩ := ok
    have edge := step (2^(d+1) * x) (by rw [width_scale pos]; omega)
    rw [tick_scale, price_scale obs hl small wide w same,
        ← Nat.mul_assoc, ← Nat.pow_succ] at edge
    exact Std.IsPreorder.le_trans _ _ _ (ih tail) edge

/-- Each sufficiently padded copy of startRow pays at least as much as
the copy padded by another three bits. -/
theorem three_more (obs : ReadsOutside P l)
    (step : ∀ x, cutoff ≤ width x → P (tick 1494 x) ≤ P x)
    {d : Nat} (hl : l ≤ d) (hc : cutoff ≤ d) :
    P (2^(d+1+3) * startRow) ≤ P (2^(d+1) * startRow) := by
  rw [Nat.pow_add, Nat.mul_assoc]
  exact check_sound obs step hl hc climb

/-- Finite sublevel sets would give a width bound below any attained price.
The contradiction also applies if monotonicity starts only at a fixed width. -/
theorem no_band_price (obs : ReadsOutside P l)
    (step : ∀ x, cutoff ≤ width x → P (tick 1494 x) ≤ P x) :
    ¬ ∀ x, ∃ b, ∀ y, P y ≤ P x → width y ≤ b := by
  intro bound
  let d := l + cutoff
  have chain (j : Nat) :
      P (2^(d+3*j+1) * startRow) ≤ P (2^(d+1) * startRow) := by
    induction j with
    | zero => simp only [Nat.mul_zero, Nat.add_zero]; exact Std.IsPreorder.le_refl _
    | succ j ih =>
      rw [show d+3*(j+1)+1 = d+3*j+1+3 by omega]
      exact Std.IsPreorder.le_trans _ _ _
        (three_more obs step (by unfold d; omega) (by unfold d; omega)) ih
  obtain ⟨b,hb⟩ := bound (2^(d+1) * startRow)
  have small := hb _ (chain b)
  rw [width_scale (show 0 < startRow by decide +kernel)] at small
  omega

/-- In particular, any fixed number of low bits still fails. -/
theorem no_proper_price (obs : ReadsEnds P l)
    (step : ∀ x, cutoff ≤ width x → P (tick 1494 x) ≤ P x) :
    ¬ ∀ x, ∃ b, ∀ y, P y ≤ P x → width y ≤ b :=
  no_band_price obs.outside step

theorem no_width_bound {price : Nat → Nat} (obs : ReadsEnds price l)
    (step : ∀ x, cutoff ≤ width x → price (tick 1494 x) ≤ price x) :
    ¬ ∀ x, width x ≤ price x := by
  intro bound
  exact no_proper_price obs step (fun x => ⟨price x, fun y h => Nat.le_trans (bound y) h⟩)

end SmallMachine1494TopPrices
