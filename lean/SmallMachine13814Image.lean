import SmallMachinePump

/-!
# The exact one-tick image of 13814

The high-first automaton in notes/small-machine-arithmetic.md has an
equivalent description by two forbidden patterns. Prove both directions
directly from the scanner, including its zero padding. The converse builds
a predecessor by peeling one target bit at a time.
-/

namespace SmallMachine13814
open SmallMachineSlow
open SmallMachinePump (run_add)

theorem flushes : Flushes 13814 := by decide +kernel

/-- No window at any offset equals p. With m = 2^w the window has w
bits, including any zeros to the left of the ordinary binary expansion. -/
def Avoid (m p x : Nat) : Prop := ∀ i : Nat, (x / 2^i) % m ≠ p

theorem avoid_step (m p x : Nat) :
    Avoid m p x ↔ x % m ≠ p ∧ Avoid m p (x/2) := by
  have shift (i : Nat) : x / 2 / 2^i = x / 2^(i+1) := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
  constructor
  · exact fun h => ⟨by simpa using h 0, fun i => by rw [shift]; exact h _⟩
  · rintro ⟨h,k⟩ (_|i)
    · simpa using h
    · rw [← shift]; apply k

/-- High-first binary avoids 1100 and does not end in 110. -/
def Image (x : Nat) : Prop := Avoid 16 12 x ∧ x % 8 ≠ 6

/-- Possible raw outputs indexed by the state before reading the word. -/
def Allows (q : State) (y : Nat) : Prop :=
  Avoid 16 12 y ∧
    if q = 0 then y % 2 = 0
    else if q = 1 then y % 2 = 1 ∧ y % 16 ≠ 13
    else y % 8 ≠ 6 ∧ y % 4 ≠ 3

private theorem bitCases (b : Bit) : b = 0 ∨ b = 1 := by revert b; decide

theorem stateCases (q : State) : q = 0 ∨ q = 1 ∨ q = 2 := by revert q; decide

/-- The three tests obey exactly the inverse of the scanner recurrence. -/
theorem allows_step (q : State) (y : Nat) :
    Allows q y ↔ ∃ b : Bit, out 13814 q b = y%2 ∧
      Allows (next 13814 q b) (y/2) := by
  have two (P : Bit → Prop) : (∃ b, P b) ↔ P 0 ∨ P 1 := by
    constructor
    · rintro ⟨b,h⟩
      rcases bitCases b with rfl | rfl
      · exact .inl h
      · exact .inr h
    · rintro (h | h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
  rw [two, Allows, avoid_step]
  rcases stateCases q with rfl | rfl | rfl
  · change (_ ∧ y%2 = 0) ↔
      (0 = y%2 ∧ Avoid 16 12 (y/2) ∧ y/2%2 = 1 ∧ y/2%16 ≠ 13) ∨
      (0 = y%2 ∧ Avoid 16 12 (y/2) ∧ y/2%8 ≠ 6 ∧ y/2%4 ≠ 3)
    by_cases h : Avoid 16 12 (y/2) <;> simp [h] <;> omega
  · change (_ ∧ y%2 = 1 ∧ y%16 ≠ 13) ↔
      (1 = y%2 ∧ Avoid 16 12 (y/2) ∧ y/2%8 ≠ 6 ∧ y/2%4 ≠ 3) ∨
      (1 = y%2 ∧ Avoid 16 12 (y/2) ∧ y/2%2 = 1 ∧ y/2%16 ≠ 13)
    by_cases h : Avoid 16 12 (y/2) <;> simp [h] <;> omega
  · change (_ ∧ y%8 ≠ 6 ∧ y%4 ≠ 3) ↔
      (0 = y%2 ∧ Avoid 16 12 (y/2) ∧ y/2%8 ≠ 6 ∧ y/2%4 ≠ 3) ∨
      (1 = y%2 ∧ Avoid 16 12 (y/2) ∧ y/2%2 = 0)
    by_cases h : Avoid 16 12 (y/2) <;> simp [h] <;> omega

theorem scan_allows (q : State) (x : Nat) : Allows q (scan 13814 q x) := by
  induction x using Nat.strongRecOn generalizing q with
  | ind x ih =>
    by_cases h : x = 0
    · subst x
      have small (n : Nat) (hn : n ≤ 2) : Avoid 16 12 n := by
        intro i
        exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_le_of_lt
          (Nat.div_le_self n _) (by omega)))
      rw [scan_zero]
      rcases stateCases q with rfl | rfl | rfl
      · exact ⟨small 2 (by decide), by decide +kernel⟩
      · exact ⟨small 1 (by decide), by decide +kernel⟩
      · exact ⟨small 0 (by decide), by decide +kernel⟩
    · rw [allows_step, scan_step flushes]
      have bit : out 13814 q (low x) < 2 := Nat.mod_lt _ (by decide)
      refine ⟨low x, by omega, ?_⟩
      rw [show (out 13814 q (low x) + 2 * scan 13814 (next 13814 q (low x)) (x/2))/2 =
        scan 13814 (next 13814 q (low x)) (x/2) by omega]
      exact ih _ (by omega) _

theorem raw_iff (q : State) (y : Nat) :
    (∃ x, scan 13814 q x = y) ↔ Allows q y := by
  constructor
  · rintro ⟨x,rfl⟩
    exact scan_allows q x
  · induction y using Nat.strongRecOn generalizing q with
    | ind y ih =>
      intro h
      by_cases hz : y = 0
      · subst y
        rcases stateCases q with rfl | rfl | rfl
        · exact ⟨1, by decide +kernel⟩
        · exact absurd h.2 (by decide)
        · exact ⟨0, by decide +kernel⟩
      obtain ⟨b,hb,ha⟩ := (allows_step q y).mp h
      obtain ⟨x,hx⟩ := ih (y/2) (by omega) _ ha
      refine ⟨b.val + 2*x, ?_⟩
      rw [scan_step flushes, show low (b.val + 2*x) = b from
          Fin.ext (by change (b.val + 2*x)%2 = b.val; omega),
        show (b.val+2*x)/2 = x by omega, hx, hb]
      omega

theorem image_iff (y : Nat) : (∃ x, tick 13814 x = y) ↔ Image y := by
  have both : (∃ x, tick 13814 x = y) ↔
      (∃ x, scan 13814 1 x = y) ∨ (∃ x, scan 13814 2 x = y) := by
    constructor
    · rintro ⟨x,rfl⟩
      rw [tick_step flushes]
      rcases bitCases (low x) with h|h
      · rw [h]; exact .inl ⟨x/2,rfl⟩
      · rw [h]; exact .inr ⟨x/2,rfl⟩
    · rintro (⟨x,h⟩ | ⟨x,h⟩)
      · refine ⟨2*x, ?_⟩
        rw [tick_step flushes, show low (2*x) = 0 from
          Fin.ext (by change (2*x)%2 = 0; omega), show 2*x/2 = x by omega]
        exact h
      · refine ⟨1+2*x, ?_⟩
        rw [tick_step flushes, show low (1+2*x) = 1 from
          Fin.ext (by change (1+2*x)%2 = 1; omega), show (1+2*x)/2 = x by omega]
        exact h
  rw [both, raw_iff, raw_iff]
  change ((Avoid 16 12 y ∧ y%2 = 1 ∧ y%16 ≠ 13) ∨
    (Avoid 16 12 y ∧ y%8 ≠ 6 ∧ y%4 ≠ 3)) ↔ (Avoid 16 12 y ∧ y%8 ≠ 6)
  by_cases h : Avoid 16 12 y <;> simp [h] <;> omega

theorem image_tick (x : Nat) : Image (tick 13814 x) :=
  (image_iff _).mp ⟨x,rfl⟩

end SmallMachine13814
