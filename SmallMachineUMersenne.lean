import SmallMachineUCell

/-!
# Sharpness of the width bound for U

A run starts with n odd readings exactly when the input ends in n ones.
Among n-bit inputs this singles out the Mersenne number 2^n - 1. Each
odd step increases the width by one, so this input attains width 2n
at time n.
-/

namespace SmallMachineU
open SmallMachineSlow SmallMachineFiveArithmetic SmallMachineRegular

/-- An extra low one persists through the step when x is odd. -/
theorem odd_double {x : Nat} (hx : x%2 = 1) : U (2*x+1) = 2*U x + 1 := by
  have step := arithmetic true 2 1 (x/2)
  change value true 2 (2*(x/2)+1) = 1 + 2*value true 2 (x/2) at step
  rw [show 2*(x/2)+1 = x by omega] at step
  rw [U, rule, if_neg (by omega), show (2*x+1)/2 = x by omega,
    rule, if_neg (by omega), step, Nat.add_comm]

private theorem next_parity (x : Nat) : U (2*x+1) % 2 = x % 2 := by
  rw [U, odd]
  omega

/-- Removing one low one removes one initial odd reading. -/
private theorem strip_one (x n : Nat) :
    (∀ i < n+1, orbit (2*x+1) i % 2 = 1) ↔ (∀ i < n, orbit x i % 2 = 1) := by
  have lift (t : Nat) (h : ∀ i < t, orbit x i % 2 = 1) :
      orbit (2*x+1) t = 2 * orbit x t + 1 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [orbit, ih (fun i hi => h i (by omega)), odd_double (h t (by omega)), orbit]
  constructor
  · intro h i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      have next := h (i+1) (by omega)
      rw [orbit, lift i (fun j hj => ih j hj (by omega)), next_parity] at next
      exact next
  · intro h i hi
    rw [lift i (fun j hj => h j (by omega))]
    omega

theorem first_odd_iff (x n : Nat) :
    (∀ i < n, orbit x i % 2 = 1) ↔ 2^n ∣ x+1 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · constructor
      · intro h
        have bad : x%2 = 1 := h 0 (by omega)
        omega
      · rintro ⟨k,hk⟩
        rw [Nat.pow_succ', Nat.mul_assoc] at hk
        omega
    · have odd_input : x = 2*(x/2)+1 := by omega
      rw [odd_input, strip_one, ih, Nat.pow_succ',
        show 2*(x/2)+1+1 = 2*(x/2+1) by omega]
      exact ⟨Nat.mul_dvd_mul_left 2, Nat.dvd_of_mul_dvd_mul_left (by decide)⟩

theorem mersenne_odd (n : Nat) : ∀ i < n, orbit (2^n-1) i % 2 = 1 := by
  apply (first_odd_iff _ _).mpr
  rw [Nat.sub_add_cancel (Nat.two_pow_pos n)]
  exact Nat.dvd_refl _

theorem first_mersenne_step (n : Nat) : U (2^(n+1)-1) = 3*2^n-1 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have odd_input : (2^(n+1)-1)%2 = 1 := mersenne_odd (n+1) 0 (by omega)
    have p := Nat.two_pow_pos (n+1)
    rw [Nat.pow_succ 2 (n+1), show 2^(n+1)*2-1 = 2*(2^(n+1)-1)+1 by omega,
      odd_double odd_input, ih, Nat.pow_succ 2 n]
    have := Nat.two_pow_pos n
    omega

private theorem count_bound (x n : Nat) :
    ones x n ≤ n ∧ (ones x n = n ↔ ∀ i < n, orbit x i % 2 = 1) := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones]
    constructor
    · omega
    constructor
    · intro h i hi
      by_cases e : i = n
      · subst i; omega
      · exact ih.2.mp (by omega) i (by omega)
    · intro h
      rw [ih.2.mpr (fun i hi => h i (by omega)), h n (by omega)]

private theorem mersenne_width_input (n : Nat) : width (2^n-1) = n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have := Nat.two_pow_pos n
    rw [Nat.pow_succ, width, if_neg (by omega), show (2^n*2-1)/2 = 2^n-1 by omega, ih]

theorem mersenne_width (n : Nat) : width (orbit (2^n-1) n) = 2*n := by
  cases n with
  | zero => decide +kernel
  | succ n =>
    have w := mersenne_width_input (n+1)
    have h := clock (width_pos.mp (by rw [w]; omega)) (n+1)
    rw [w, (count_bound _ _).2.mpr (mersenne_odd (n+1))] at h
    omega

private theorem below (x : Nat) : x < 2^(width x) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x = 0
    · subst x; decide +kernel
    have := ih (x/2) (by omega)
    rw [width, if_neg h, Nat.pow_succ]
    omega

theorem mersenne_unique {x n : Nat} (small : x < 2^n) :
    (∀ i < n, orbit x i % 2 = 1) ↔ x = 2^n-1 := by
  constructor
  · intro all_odd
    have := Nat.le_of_dvd (by omega) ((first_odd_iff x n).mp all_odd)
    omega
  · rintro rfl
    exact mersenne_odd n

/-- The Mersenne seed is the unique n-bit input attaining width 2n
after n steps. -/
theorem width_sharp_iff {x n : Nat} (hw : width x = n) :
    width (orbit x n) = 2*n ↔ x = 2^n-1 := by
  constructor
  · intro hit
    by_cases hx : x = 0
    · subst x
      rw [width, if_pos rfl] at hw
      subst n; decide
    have count := clock (by omega : 0 < x) n
    have all_odd := (count_bound x n).2.mp (by omega)
    have bound := below x
    rw [hw] at bound
    exact (mersenne_unique bound).mp all_odd
  · rintro rfl
    exact mersenne_width n

/-- The first n shortcut Collatz steps also have a closed formula on
inputs whose bottom n bits are ones. -/
theorem shortcut_block (n k : Nat) (hk : 0 < k) :
    Nat.repeat (rule false) n (2^n*k-1) = 3^n*k-1 := by
  induction n generalizing k with
  | zero => simp [Nat.repeat]
  | succ n ih =>
    have front (f : Nat → Nat) (m x : Nat) :
        Nat.repeat f (m+1) x = Nat.repeat f m (f x) := by
      induction m with
      | zero => rfl
      | succ m ih => exact congrArg f ih
    have p := Nat.mul_pos (Nat.two_pow_pos n) hk
    rw [front, Nat.pow_succ', Nat.mul_assoc,
      show 2*(2^n*k)-1 = 2*(2^n*k-1)+1 by omega, shortcut,
      show 3*(2^n*k-1)+2 = 2^n*(3*k)-1 by rw [Nat.mul_left_comm (2^n) 3]; omega,
      ih (3*k) (by omega), Nat.pow_succ, Nat.mul_assoc]

theorem shortcut_mersenne (n : Nat) : Nat.repeat (rule false) n (2^n-1) = 3^n-1 := by
  simpa using shortcut_block n 1 (by decide)

end SmallMachineU
