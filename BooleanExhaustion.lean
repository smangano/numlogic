import BooleanCollatz
import CollatzDigitEnvelope

/-!
# What the wires hold when a finite input runs out

After `n` ticks the shortcut circuit has read `n` input wires. If `s` of the
low-wire readings were true, the content of the wires is

    state + 3^s * (unread wires),      state < 3^s.

So the state is the remainder of the current value modulo `3^s`, and an input
that fits in `n` wires leaves exactly its state on the wires. This file proves
that the states are unrestricted: every positive integer prime to three occurs
as the content of the wires after some input has been read completely, at
every level `s` with `a < 3^s`. A statement about the behaviour of all finite
inputs after their last lit wire has been read is therefore a statement about
the orbit of every positive integer prime to three.

The arithmetic part reuses `CollatzDescent.iterate_add_pow_mul` and
`CollatzDigitEnvelope.digit_envelope`. The last section transfers the result
to the stream model of `BooleanCollatz` through the binary word of a number.
-/

namespace BooleanMachine

open CollatzDescent CollatzRunDescent CollatzDigitEnvelope

/-! ## State and unread wires -/

theorem three_pow_odd (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => rfl
  | succ s ih => rw [Nat.pow_succ]; omega

theorem iterate_succ_end (x n : Nat) : iterate x (n+1) = step (iterate x n) := by
  rw [iterate_add_steps x n 1]
  rfl

theorem oddCount_succ_end (x n : Nat) :
    oddCount x (n+1) = oddCount x n + (if iterate x n % 2 = 0 then 0 else 1) := by
  rw [oddCount_add_steps x n 1]
  rfl

/-- Divide the value after `n` ticks by `3^s`. The quotient is the unread part
of the input and the remainder is the value reached from the wires already
read. -/
theorem state_and_unread (x n : Nat) :
    iterate x n = iterate (x % 2^n) n + 3 ^ (oddCount x n) * (x / 2^n) ∧
      iterate (x % 2^n) n < 3 ^ (oddCount x n) := by
  have split : x = x % 2^n + 2^n * (x / 2^n) := (Nat.mod_add_div x (2^n)).symm
  have fits : x % 2^n < 2^n := Nat.mod_lt x (Nat.pow_pos (by decide))
  have count : oddCount x n = oddCount (x % 2^n) n := by
    conv => lhs; rw [split]
    exact oddCount_add_pow_mul _ _ _
  constructor
  · conv => lhs; rw [split]
    rw [iterate_add_pow_mul, count]
  · rw [count]
    have := digit_envelope (x % 2^n) n fits
    omega

/-- Wire `n` of the input is the parity of the current value plus the parity
of the state. -/
theorem wire_is_wrap (x n : Nat) :
    (x / 2^n) % 2 = (iterate x n + iterate (x % 2^n) n) % 2 := by
  have h := (state_and_unread x n).1
  have odd := three_pow_odd (oddCount x n)
  have prod : (3 ^ (oddCount x n) * (x / 2^n)) % 2 = (x / 2^n) % 2 := by
    rw [Nat.mul_mod, odd, Nat.one_mul, Nat.mod_mod]
  omega

/-! ## Every state occurs -/

/-- `Held s a`: some input fitting in `n` wires has value `a` after `n` ticks,
of which `s` read a true low wire. -/
def Held (s a : Nat) : Prop :=
  ∃ n r, r < 2^n ∧ oddCount r n = s ∧ iterate r n = a

theorem held_zero : Held 0 0 := ⟨0, 0, by decide, rfl, rfl⟩

/-- Read one more input wire `b`. -/
theorem Held.extend {s a : Nat} (h : Held s a) (b : Nat) (hb : b ≤ 1) :
    Held (s + (if (a + 3^s * b) % 2 = 0 then 0 else 1)) (step (a + 3^s * b)) := by
  obtain ⟨n, r, hr, hs, ha⟩ := h
  refine ⟨n+1, r + 2^n * b, ?_, ?_, ?_⟩
  · have small : 2^n * b ≤ 2^n := by
      calc 2^n * b ≤ 2^n * 1 := Nat.mul_le_mul_left _ hb
        _ = 2^n := Nat.mul_one _
    rw [Nat.pow_succ]
    omega
  · rw [oddCount_succ_end, oddCount_add_pow_mul, iterate_add_pow_mul, hs, ha]
  · rw [iterate_succ_end, iterate_add_pow_mul, hs, ha]

theorem Held.even {s a b c : Nat} (h : Held s a) (hb : b ≤ 1)
    (e : a + 3^s * b = 2 * c) : Held s c := by
  have ext := h.extend b hb
  rw [e] at ext
  simpa using ext

theorem Held.odd {s a b m : Nat} (h : Held s a) (hb : b ≤ 1)
    (e : a + 3^s * b = 1 + 2 * m) : Held (s+1) (3 * m + 2) := by
  have ext := h.extend b hb
  rw [e] at ext
  have parity : (1 + 2 * m) % 2 ≠ 0 := by omega
  simpa [parity] using ext

/-- Halving modulo `3^s` stays among the held values. -/
theorem Held.undouble {s c : Nat} (hc : c < 3^s) (h : Held s ((2 * c) % 3^s)) :
    Held s c := by
  by_cases small : 2 * c < 3^s
  · rw [Nat.mod_eq_of_lt small] at h
    exact h.even (b := 0) (by decide) (by omega)
  · have value : (2 * c) % 3^s = 2 * c - 3^s := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [value] at h
    exact h.even (b := 1) (by decide) (by omega)

/-- The values `2` and `8` modulo nine are entered from the level below. -/
private theorem enter {t : Nat}
    (ih : ∀ a, 0 < a → a < 3^(t+1) → a % 3 ≠ 0 → Held (t+1) a)
    (c : Nat) (hc : c < 3^(t+2)) (h9 : c % 9 = 2 ∨ c % 9 = 8) :
    Held (t+2) c := by
  have p1 : 3^(t+1) = 3^t * 3 := by rw [Nat.pow_succ]
  have p2 : 3^(t+2) = 3^t * 9 := by
    rw [show t+2 = (t+1)+1 from rfl, Nat.pow_succ, p1]
    omega
  have pos : 0 < 3^t := Nat.pow_pos (by decide)
  -- `A` is the odd value below, `3*A+1 = 2*c`.
  by_cases low : (2 * c - 1) / 3 < 3^(t+1)
  · have held := ih ((2 * c - 1) / 3) (by omega) low (by omega)
    have next := held.odd (b := 0) (m := ((2 * c - 1) / 3 - 1) / 2) (by decide) (by omega)
    have same : 3 * (((2 * c - 1) / 3 - 1) / 2) + 2 = c := by omega
    rwa [same] at next
  · have held := ih ((2 * c - 1) / 3 - 3^(t+1)) (by omega) (by omega) (by omega)
    have next := held.odd (b := 1) (m := ((2 * c - 1) / 3 - 1) / 2) (by decide) (by omega)
    have same : 3 * (((2 * c - 1) / 3 - 1) / 2) + 2 = c := by omega
    rwa [same] at next

/-- Every positive integer prime to three below `3^s` is held at level `s`. -/
theorem every_state_occurs (s : Nat) :
    ∀ a, 0 < a → a < 3^s → a % 3 ≠ 0 → Held s a := by
  induction s with
  | zero =>
    intro a pos small
    have : a < 1 := small
    omega
  | succ s ih =>
    cases s with
    | zero =>
      intro a pos small prime
      have two : Held 1 2 := by
        have := held_zero.odd (b := 1) (m := 0) (by decide) (by decide)
        simpa using this
      have one : Held 1 1 := two.even (b := 0) (by decide) (by decide)
      have cases : a = 1 ∨ a = 2 := by
        have : a < 3 := small
        omega
      rcases cases with rfl | rfl
      · exact one
      · exact two
    | succ t =>
      have p2 : 3^(t+2) = 3^t * 9 := by
        rw [show t+2 = (t+1)+1 from rfl, Nat.pow_succ, Nat.pow_succ]
        omega
      have nine : 9 ∣ 3^(t+2) := ⟨3^t, by rw [p2, Nat.mul_comm]⟩
      have mpos : 0 < 3^(t+2) := Nat.pow_pos (by decide)
      have red (c : Nat) : (2 * c) % 3^(t+2) % 9 = (2 * c) % 9 :=
        Nat.mod_mod_of_dvd _ nine
      have lt (c : Nat) : (2 * c) % 3^(t+2) < 3^(t+2) := Nat.mod_lt _ mpos
      have entry := enter ih
      intro a pos small prime
      have classes : a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 7 ∨ a % 9 = 8 := by
        omega
      rcases classes with h | h | h | h | h | h
      · -- 1 -> 2
        apply Held.undouble small
        exact entry _ (lt a) (by rw [red]; omega)
      · exact entry a small (Or.inl h)
      · -- 4 -> 8
        apply Held.undouble small
        exact entry _ (lt a) (by rw [red]; omega)
      · -- 5 -> 1 -> 2
        apply Held.undouble small
        apply Held.undouble (lt a)
        have first : (2 * a) % 3^(t+2) % 9 = 1 := by rw [red]; omega
        exact entry _ (lt _) (by rw [red]; omega)
      · -- 7 -> 5 -> 1 -> 2
        apply Held.undouble small
        apply Held.undouble (lt a)
        apply Held.undouble (lt _)
        have first : (2 * a) % 3^(t+2) % 9 = 5 := by rw [red]; omega
        have second : (2 * ((2 * a) % 3^(t+2))) % 3^(t+2) % 9 = 1 := by rw [red]; omega
        exact entry _ (lt _) (by rw [red]; omega)
      · exact entry a small (Or.inr h)

/-- At the tick that reads the top lit wire, the value lies strictly between
half of `3^s` and `3^s`, so it determines `s`. -/
theorem exhaustion_window (x n : Nat) (top : 2^n ≤ x) (fits : x < 2^(n+1)) :
    3 ^ (oddCount x (n+1)) ≤ 2 * iterate x (n+1) ∧
      iterate x (n+1) < 3 ^ (oddCount x (n+1)) := by
  constructor
  · exact high_bit_normalized_endpoint x n top
  · have := digit_envelope x (n+1) fits
    omega

/-- Conversely every value prime to three in the upper half of `3^s` is reached
at the very tick that reads the top lit wire of some input. Together with
`exhaustion_window` this says which numbers a finite input can leave behind at
the moment it runs out: those between half of a power of three and that power. -/
theorem exact_exhaustion (s a : Nat) (upper : 3^s < 2 * a) (small : a < 3^s)
    (prime : a % 3 ≠ 0) :
    ∃ n r, 2^n ≤ r ∧ r < 2^(n+1) ∧ oddCount r (n+1) = s ∧ iterate r (n+1) = a := by
  obtain ⟨n, r, fits, count, value⟩ := every_state_occurs s a (by omega) small prime
  cases n with
  | zero =>
    have r0 : r = 0 := by
      have : r < 1 := fits
      omega
    subst r0
    have a0 : a = 0 := value.symm
    omega
  | succ n =>
    refine ⟨n, r, ?_, fits, count, value⟩
    apply Nat.le_of_not_lt
    intro low
    have env := digit_envelope r n low
    rw [iterate_succ_end] at value
    rw [oddCount_succ_end] at count
    by_cases even : iterate r n % 2 = 0
    · have same : oddCount r n = s := by simpa [even] using count
      have half : step (iterate r n) = iterate r n / 2 := by simp [step, even]
      rw [half] at value
      rw [same] at env
      omega
    · have next : oddCount r n + 1 = s := by simpa [even] using count
      have odd : step (iterate r n) = (3 * iterate r n + 1) / 2 := by simp [step, even]
      rw [odd] at value
      have pow : 3^s = 3^(oddCount r n) * 3 := by rw [← next, Nat.pow_succ]
      omega

/-- A value prime to three stays prime to three. -/
theorem step_unit {y : Nat} (unit : y % 3 ≠ 0) : step y % 3 ≠ 0 := by
  unfold step
  split <;> omega

theorem iterate_unit {y : Nat} (unit : y % 3 ≠ 0) (n : Nat) : iterate y n % 3 ≠ 0 := by
  induction n generalizing y with
  | zero => exact unit
  | succ n ih => exact ih (step_unit unit)

/-- After at least one true reading the value is prime to three. -/
theorem unit_after_odd (x n : Nat) (some : 0 < oddCount x n) : iterate x n % 3 ≠ 0 := by
  induction n generalizing x with
  | zero => exact absurd some (by simp)
  | succ n ih =>
    by_cases even : x % 2 = 0
    · have rest : oddCount x (n+1) = oddCount (step x) n := by simp [oddCount, even]
      rw [rest] at some
      exact ih (step x) some
    · have two : step x % 3 ≠ 0 := by
        unfold step
        rw [if_neg even]
        omega
      exact iterate_unit two n

/-- The values held at the tick that reads the top lit wire, after `s` true
readings, are exactly the integers prime to three strictly between half of
`3^s` and `3^s`. -/
theorem exhaustion_values (s a : Nat) :
    (∃ n r, 2^n ≤ r ∧ r < 2^(n+1) ∧ oddCount r (n+1) = s ∧ iterate r (n+1) = a) ↔
      (3^s < 2 * a ∧ a < 3^s ∧ a % 3 ≠ 0) := by
  constructor
  · rintro ⟨n, r, top, fits, count, value⟩
    have window := exhaustion_window r n top fits
    rw [count, value] at window
    have odd := three_pow_odd s
    have spos : 0 < s := by
      apply Nat.pos_of_ne_zero
      intro zero
      rw [zero] at window
      have := window.1
      have := window.2
      omega
    have unit := unit_after_odd r (n+1) (by rw [count]; exact spos)
    rw [value] at unit
    exact ⟨by omega, window.2, unit⟩
  · rintro ⟨upper, small, prime⟩
    exact exact_exhaustion s a upper small prime

/-! ## The same statements for streams -/

/-- The binary word of a number, low wire first. -/
def bitsOf : Nat → Bits
  | x, 0 => decide (x % 2 = 1)
  | x, i+1 => bitsOf (x / 2) i

@[simp] theorem bitsOf_zero (x : Nat) : bitsOf x 0 = decide (x % 2 = 1) := rfl
@[simp] theorem bitsOf_succ (x i : Nat) : bitsOf x (i+1) = bitsOf (x / 2) i := rfl

theorem tail_bitsOf (x : Nat) : tail (bitsOf x) = bitsOf (x / 2) := rfl

theorem bitsOf_nothing (i : Nat) : bitsOf 0 i = false := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem bitsOf_finite {x n : Nat} (fits : x < 2^n) : ∀ i, n ≤ i → bitsOf x i = false := by
  induction n generalizing x with
  | zero =>
    have zero : x = 0 := by
      have : x < 1 := fits
      omega
    subst zero
    intro i _
    exact bitsOf_nothing i
  | succ n ih =>
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      have half : x / 2 < 2^n := by
        rw [Nat.pow_succ] at fits
        omega
      exact ih half i (by omega)

def carryValue : Carry → Nat
  | .c0 => 0
  | .c1 => 1
  | .c2 => 2

/-- The carry circuit triples a word and adds its incoming carry. -/
theorem mul_bitsOf (c : Carry) (u : Nat) :
    mul c (bitsOf u) = bitsOf (3 * u + carryValue c) := by
  funext i
  induction i generalizing c u with
  | zero =>
    rcases Nat.mod_two_eq_zero_or_one u with h | h <;>
      cases c <;> simp [emit, carryValue, h] <;> omega
  | succ i ih =>
    rw [mul_succ, tail_bitsOf, ih, bitsOf_succ]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one u with h | h <;>
      cases c <;> simp [next, carryValue, h] <;> omega

theorem collatz_bitsOf (x : Nat) : collatz (bitsOf x) = bitsOf (step x) := by
  unfold collatz
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have even : step x = x / 2 := by simp [step, h]
    simp [h, even, tail_bitsOf]
  · have odd : step x = 3 * (x / 2) + 2 := by
      unfold step
      rw [if_neg (by omega)]
      omega
    simp [h, odd, tail_bitsOf, mul_bitsOf, carryValue]

theorem run_bitsOf (x n : Nat) : run collatz (bitsOf x) n = bitsOf (iterate x n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [run_succ, collatz_bitsOf, ih, iterate_succ]

/-- Every positive integer prime to three is what the wires hold at some tick
`n` of an input whose wires from `n` on are all false. -/
theorem wires_after_exhaustion (a : Nat) (pos : 0 < a) (prime : a % 3 ≠ 0) :
    ∃ (x : Bits) (n : Nat), (∀ i, n ≤ i → x i = false) ∧
      run collatz x n = bitsOf a := by
  obtain ⟨n, r, fits, _, value⟩ :=
    every_state_occurs a a pos (Nat.lt_pow_self (by decide)) prime
  exact ⟨bitsOf r, n, bitsOf_finite fits, by rw [run_bitsOf, value]⟩

/-- Whatever is true of the wires at every tick from exhaustion on, for every
finite input, is true of the binary word of every positive integer prime to
three. The all-false tail of the input therefore carries no information that
survives the tick at which the last lit wire is read. -/
theorem post_exhaustion_invariant (P : Bits → Prop)
    (always : ∀ (x : Bits) (n : Nat), (∀ i, n ≤ i → x i = false) → P (run collatz x n)) :
    ∀ a, 0 < a → a % 3 ≠ 0 → P (bitsOf a) := by
  intro a pos prime
  obtain ⟨x, n, finite, value⟩ := wires_after_exhaustion a pos prime
  rw [← value]
  exact always x n finite

end BooleanMachine
