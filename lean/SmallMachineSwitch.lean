import SmallMachineFiveArithmetic

/-!
# A carry switch with seven-cycles arbitrarily close to shortcut Collatz

Set Q = 2^k for k ≥ 1. On odd x, process bits 1 through k-1 by the
shortcut carry rule. Process bit k and above by the alternative rule.
The carry into bit k is floor((3*(x%Q)+1)/Q). Use the mask formula of
SmallMachineFiveArithmetic on that high part. Bit zero is the parity bit.
-/

namespace SmallMachineSwitch
open SmallMachineSlow SmallMachineFiveArithmetic

def carry (Q x : Nat) : State :=
  let a := 3 * (x % Q) + 1
  if a < Q then 0 else if a < 2*Q then 1 else 2

def step (Q x : Nat) : Nat :=
  if x % 2 = 0 then x / 2
  else (3*x+1)/2 + Q * mask true (carry Q x) (x/Q)

theorem even_step {x : Nat} (Q : Nat) (h : x%2 = 0) :
    step Q x = x/2 := by simp [step, h]

theorem odd_step {x : Nat} (Q : Nat) (h : x%2 = 1) :
    step Q x = (3*x+1)/2 + Q * mask true (carry Q x) (x/Q) := by
  rw [step, if_neg (by omega)]

/-- Switching immediately gives the convergent alternative. -/
theorem first (x : Nat) : step 2 x = rule true x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [even_step _ h, rule, if_pos h]
  · rw [odd_step _ h, rule, if_neg (by omega)]
    have c : carry 2 x = 2 := by simp [carry, h]
    rw [c, value]
    change _ = 3*(x/2)+2+_
    omega

private theorem shortcut_step {x : Nat} (h : x%2 = 1) :
    rule false x = (3*x+1)/2 := by
  have e := shortcut (x/2)
  rw [show 2*(x/2)+1 = x by omega] at e
  omega

/-- The low k output bits agree for every input when Q = 2^k. -/
theorem low_bits (Q x : Nat) : step Q x % Q = rule false x % Q := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [even_step _ h, rule, if_pos h]
  · rw [odd_step _ h, shortcut_step h, Nat.add_mul_mod_self_left]

theorem below {Q x : Nat} (lt : x < Q) : step Q x = rule false x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [even_step _ h, rule, if_pos h]
  · rw [odd_step _ h, shortcut_step h, Nat.div_eq_of_lt lt]
    simp [mask]

private theorem mask_one (c : State) :
    mask true c 1 = if c = 0 then 1 else 0 := by
  revert c
  decide +kernel

/-- One high bit remains. The only possible correction is Q. -/
theorem one_high {Q x : Nat} (h : x%2 = 1) (lo : Q ≤ x) (hi : x < 2*Q) :
    step Q x = (3*x+1)/2 + if 3*(x-Q)+1 < Q then Q else 0 := by
  have d : x/Q = 1 := (Nat.div_eq_of_lt_le (k := 1) (by simpa using lo)
    (by simpa using hi))
  have r : x%Q = x-Q := by
    have eq := Nat.mod_add_div x Q
    rw [d, Nat.mul_one] at eq
    omega
  rw [odd_step _ h, d, mask_one, carry, r]
  split <;> simp
  split <;> simp

private theorem seven_steps (m : Nat) :
    let f := step (94*m+42)
    f (48*m+23) = 72*m+35 ∧
    f (72*m+35) = 108*m+53 ∧
    f (108*m+53) = 256*m+122 ∧
    f (256*m+122) = 128*m+61 ∧
    f (128*m+61) = 192*m+92 ∧
    f (192*m+92) = 96*m+46 ∧
    f (96*m+46) = 48*m+23 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [below (by omega), shortcut_step (by omega)]; omega
  · rw [below (by omega), shortcut_step (by omega)]; omega
  · rw [one_high (by omega) (by omega) (by omega), if_pos (by omega)]; omega
  · rw [even_step _ (by omega)]; omega
  · rw [one_high (by omega) (by omega) (by omega), if_neg (by omega)]; omega
  · rw [even_step _ (by omega)]; omega
  · rw [even_step _ (by omega)]; omega

private theorem progression (j : Nat) : ∃ m, 2^(9+23*j) = 94*m+42 := by
  induction j with
  | zero => exact ⟨5, by decide⟩
  | succ j ih =>
    obtain ⟨m,e⟩ := ih
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.pow_add, e, show 2^23 = 8388608 by decide]
    exact ⟨8388608*m+3748101, by omega⟩

/-- Every listed cutoff has a cycle of least period seven whose first
point is positive and strictly below the cutoff. -/
theorem seven (j : Nat) :
    let Q := 2^(9+23*j)
    ∃ x, 1 < x ∧ x < Q ∧ Nat.repeat (step Q) 7 x = x ∧
      ∀ i, 0 < i → i < 7 → Nat.repeat (step Q) i x ≠ x := by
  obtain ⟨m,e⟩ := progression j
  dsimp only
  rw [e]
  obtain ⟨a,b,c,d,f,g,h⟩ := seven_steps m
  refine ⟨48*m+23, by omega, by omega, ?_, ?_⟩
  · simp only [Nat.repeat,a,b,c,d,f,g,h]
  · intro i pos lt
    have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Nat.repeat,a,b,c,d,f,g] <;> omega

private theorem growth (x : Nat) : rule false x ≤ 2*x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [rule, if_pos h]; omega
  · rw [shortcut_step h]; omega

/-- One machine reproduces all observed shortcut iterates in any given
finite range of seeds and times, yet has a positive seven-cycle. -/
theorem finite_observations (bits ticks : Nat) :
    ∃ k, bits ≤ k ∧
      (∀ x < 2^bits, ∀ t ≤ ticks,
        Nat.repeat (step (2^k)) t x = Nat.repeat (rule false) t x) ∧
      (∃ y, 1 < y ∧ y < 2^k ∧ Nat.repeat (step (2^k)) 7 y = y ∧
        ∀ i, 0 < i → i < 7 → Nat.repeat (step (2^k)) i y ≠ y) := by
  let j := bits + ticks
  let k := 9 + 23*j
  refine ⟨k, by unfold k j; omega, ?_, seven j⟩
  intro x hx t ht
  have size (s : Nat) : Nat.repeat (rule false) s x < 2^(bits+s) := by
    induction s with
    | zero => exact hx
    | succ s ih =>
      rw [Nat.repeat, ← Nat.add_assoc, Nat.pow_succ]
      exact Nat.lt_of_le_of_lt (growth _) (by omega)
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.repeat, Nat.repeat, ih (by omega)]
    exact below (Nat.lt_of_lt_of_le (size t)
      (Nat.pow_le_pow_right (by decide) (by unfold k j; omega)))

end SmallMachineSwitch
