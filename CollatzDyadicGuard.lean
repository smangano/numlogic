import CollatzDescent

/-!
# A dyadic proof guard for two shortcut machines

The Boolean parameter is a decidable test on individual natural numbers.
For each code k, an entire residue class can acquire an extra translation.
Its low digits vanish through all the digits used to select the class.
The translation turns one explicit odd seed into a cycle avoiding 1.

The baseline agrees with Collatz on 13 classes modulo 16 and is proved
to terminate. The exact variant uses Collatz itself as the unguarded map.
The theorems here are arithmetic reductions. They do not formalize the
metatheory of PA or assume the Collatz conjecture.
-/

namespace CollatzDyadicGuard

open CollatzDescent

/-- Two replacements force descent on the baseline. -/
def base (useExact : Bool) (n : Nat) : Nat :=
  if useExact then step n
  else if n % 8 = 7 then (n-1)/2
  else if n % 16 = 11 then (n-1)/2 + 4
  else step n

theorem baseline_agrees (n : Nat) (h₇ : n % 8 ≠ 7) (h₁₁ : n % 16 ≠ 11) :
    base false n = step n := by simp [base, h₇, h₁₁]

def run (f : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => n
  | t+1 => run f (f n) t

def Halts (f : Nat → Nat) : Prop :=
  ∀ n, 0 < n → ∃ t, run f n t = 1

private theorem run_add (f : Nat → Nat) (n j t : Nat) :
    run f n (j+t) = run f (run f n j) t := by
  induction j generalizing n with
  | zero => simp [run]
  | succ j ih => rw [Nat.succ_add, run, ih]; rfl

private theorem base_even (e : Bool) (n : Nat) (even : n % 2 = 0) :
    base e n = n/2 := by
  have h₇ : n % 8 ≠ 7 := by omega
  have h₁₁ : n % 16 ≠ 11 := by omega
  simp [base, step, even, h₇, h₁₁]

private theorem base_one (e : Bool) (n : Nat) (one : n % 4 = 1) :
    base e n = (3*n+1)/2 := by
  have h₇ : n % 8 ≠ 7 := by omega
  have h₁₁ : n % 16 ≠ 11 := by omega
  have h₂ : n % 2 ≠ 0 := by omega
  simp [base, step, h₂, h₇, h₁₁]

private theorem base_descends (n : Nat) (large : 1 < n) :
    ∃ t, 0 < run (base false) n t ∧ run (base false) n t < n := by
  by_cases even : n%2 = 0
  · refine ⟨1, ?_⟩
    simp only [run, base_even _ _ even]
    omega
  by_cases one : n%4 = 1
  · refine ⟨2, ?_⟩
    simp only [run, base_one _ _ one, base_even _ ((3*n+1)/2) (by omega)]
    omega
  by_cases three : n%16 = 3
  · refine ⟨4, ?_⟩
    have first : base false n = (3*n+1)/2 := by
      rw [baseline_agrees n (by omega) (by omega), step, if_neg even]
    let y := (3*n+1)/2
    let z := (3*y+1)/2
    have second : base false y = z := base_one _ _ (by dsimp [y]; omega)
    have third : base false z = z/2 := base_even _ _ (by dsimp [z,y]; omega)
    have fourth : base false (z/2) = z/2/2 := base_even _ _ (by dsimp [z,y]; omega)
    change 0 < base false (base false (base false (base false n))) ∧
      base false (base false (base false (base false n))) < n
    rw [first, second, third, fourth]
    dsimp [z,y]
    omega
  refine ⟨1, ?_⟩
  change 0 < base false n ∧ base false n < n
  simp only [base, Bool.false_eq_true, ↓reduceIte]
  split
  · omega
  · split <;> omega

theorem baseline_halts : Halts (base false) := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases one : n = 1
    · exact ⟨0, one⟩
    obtain ⟨k, pos, desc⟩ := base_descends n (by omega)
    obtain ⟨t, hit⟩ := ih _ desc pos
    exact ⟨k+t, (run_add _ _ _ _).trans hit⟩

/-- Each k names a different odd input mapping to an exact power of two. -/
def exponent (k : Nat) := 2*k+3

def seed : Nat → Nat
  | 0 => 5
  | k+1 => 4*seed k+1

theorem seed_equation (k : Nat) : 3 * seed k + 1 = 2^(exponent k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [seed, show exponent (k+1)+1 = exponent k+1+2 by unfold exponent; omega,
      Nat.pow_add, ← ih]
    omega

theorem seed_shape (k : Nat) : 1 < seed k ∧ seed k % 4 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [seed]; omega

/-- The cylinder is recognized by the lowest `exponent k + 2` bits,
where `exponent k = 2*k+3`. -/
def Selected (n k : Nat) : Prop :=
  (3*n+1) % 2^(exponent k+2) = 2^(exponent k+1)

instance (n k : Nat) : Decidable (Selected n k) := by unfold Selected; infer_instance

private theorem selected_self (k : Nat) : Selected (seed k) k := by
  unfold Selected
  rw [seed_equation]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))

private theorem selected_unique (n k j : Nat) (hk : Selected n k) (hj : Selected n j) :
    k = j := by
  have impossible (a b : Nat) (ha : Selected n a) (hb : Selected n b) (lt : a < b) :
      False := by
    have large : exponent a+2 ≤ exponent b+1 := by unfold exponent; omega
    have div := Nat.pow_dvd_pow 2 large
    have top := Nat.pow_dvd_pow 2 (show exponent a+2 ≤ exponent b+2 by omega)
    unfold Selected at ha hb
    rw [← Nat.mod_mod_of_dvd _ top, hb, Nat.mod_eq_zero_of_dvd div] at ha
    exact Nat.ne_of_gt (Nat.two_pow_pos _) ha.symm
  rcases Nat.lt_trichotomy k j with lt | eq | gt
  · exact (impossible _ _ hk hj lt).elim
  · exact eq
  · exact (impossible _ _ hj hk gt).elim

def offset (k : Nat) := 2^(exponent k) * (seed k - 1)

private theorem offset_low (k : Nat) : 2^(exponent k+2) ∣ offset k := by
  unfold offset
  rw [Nat.pow_add]
  have div : 2^2 ∣ seed k - 1 := Nat.dvd_of_mod_eq_zero (by
    have := seed_shape k
    omega)
  exact Nat.mul_dvd_mul_left _ div

/-- Scan only as many codes as there are bits of 3n+1. At most one
summand can be nonzero. -/
private def scan (bad : Nat → Bool) (n : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => scan bad n j + if Selected n j ∧ bad j = true then offset j else 0

def correction (bad : Nat → Bool) (n : Nat) :=
  scan bad n ((3*n+1).log2+1)

private theorem selected_within (n k : Nat) (hk : Selected n k) :
    k < (3*n+1).log2+1 := by
  have bound : 2^(exponent k+1) ≤ 3*n+1 := by
    unfold Selected at hk
    rw [← hk]
    exact Nat.mod_le _ _
  have := (Nat.le_log2 (by omega : 3*n+1 ≠ 0)).mpr bound
  unfold exponent at this
  omega

private theorem scan_clear (bad : Nat → Bool) (n r : Nat)
    (clear : ∀ j < r, Selected n j → bad j = false) :
    scan bad n r = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have off : ¬(Selected n r ∧ bad r = true) := by
      rintro ⟨h, yes⟩
      rw [clear _ (by omega) h] at yes
      contradiction
    rw [scan, if_neg off, Nat.add_zero, ih (fun j hj => clear j (by omega))]

theorem correction_on_class (bad : Nat → Bool) (n k : Nat)
    (hk : Selected n k) (yes : bad k = true) : correction bad n = offset k := by
  have fixed (r : Nat) (large : k < r) : scan bad n r = offset k := by
    induction r with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ large) with rfl | lt
      · rw [scan, if_pos ⟨hk, yes⟩, scan_clear, Nat.zero_add]
        intro j hj sel
        have := selected_unique n j k sel hk
        omega
      · have off : ¬(Selected n r ∧ bad r = true) := by
          intro h
          have := selected_unique n k r hk h.1
          omega
        rw [scan, if_neg off, Nat.add_zero, ih lt]
  exact fixed _ (selected_within n k hk)

private theorem scan_upper (bad : Nat → Bool) (n r : Nat)
    (large : (3*n+1).log2+1 ≤ r) : scan bad n r = correction bad n := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le large with eq | lt
    · unfold correction
      rw [eq]
    · have off : ¬(Selected n r ∧ bad r = true) := by
        intro h
        have := selected_within n r h.1
        omega
      rw [scan, if_neg off, Nat.add_zero, ih (by omega)]

private theorem scan_congr (bad : Nat → Bool) (x y m r : Nat)
    (same : x % 2^m = y % 2^m) :
    scan bad x r % 2^m = scan bad y r % 2^m := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [scan, scan, Nat.add_mod, Nat.add_mod (scan bad y r), ih]
    by_cases le : exponent r+2 ≤ m
    · have eq : (3*x+1) % 2^(exponent r+2) = (3*y+1) % 2^(exponent r+2) := by
        have div := Nat.pow_dvd_pow 2 le
        have low : x % 2^(exponent r+2) = y % 2^(exponent r+2) := by
          rw [← Nat.mod_mod_of_dvd _ div, ← Nat.mod_mod_of_dvd y div, same]
        apply Nat.add_mod_eq_add_mod_right
        rw [Nat.mul_mod, Nat.mul_mod 3 y, low]
      have test : Selected x r ↔ Selected y r := by unfold Selected; rw [eq]
      by_cases hit : Selected y r <;> simp [test, hit]
    · have zero : offset r % 2^m = 0 := Nat.mod_eq_zero_of_dvd
        (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (offset_low r))
      split <;> split <;> simp [zero]

/-- The extra translation respects every input congruence, even when
the truth values at every proof code are arbitrary. -/
theorem correction_congr (bad : Nat → Bool) (x y m : Nat)
    (same : x % 2^m = y % 2^m) :
    correction bad x % 2^m = correction bad y % 2^m := by
  let r := (3*x+1).log2 + (3*y+1).log2 + 1
  have h := scan_congr bad x y m r same
  rw [scan_upper _ x r (by dsimp [r]; omega), scan_upper _ y r (by dsimp [r]; omega)] at h
  exact h

/-- Both versions leave even inputs unchanged from Collatz. -/
def guarded (useExact : Bool) (bad : Nat → Bool) (n : Nat) : Nat :=
  if n % 2 = 0 then n/2 else base useExact n + correction bad n

theorem guarded_even (e : Bool) (bad : Nat → Bool) (n : Nat) (even : n%2 = 0) :
    guarded e bad n = n/2 := by rw [guarded, if_pos even]

theorem guarded_clear (e : Bool) (bad : Nat → Bool) (clean : ∀ k, bad k = false) :
    guarded e bad = base e := by
  funext n
  unfold guarded
  split
  · exact (base_even _ _ (by assumption)).symm
  · rw [correction, scan_clear _ _ _ (fun j _ _ => clean j), Nat.add_zero]

theorem trap_step (e : Bool) (bad : Nat → Bool) (k : Nat) (yes : bad k = true) :
    guarded e bad (seed k) = 2^exponent k * seed k := by
  obtain ⟨large, one⟩ := seed_shape k
  have odd : seed k % 2 ≠ 0 := by omega
  rw [guarded, if_neg odd, base_one _ _ one, seed_equation, Nat.pow_succ,
    Nat.mul_div_cancel _ (by decide : 0 < 2),
    correction_on_class bad _ k (selected_self k) yes, offset, Nat.mul_sub_left_distrib,
    Nat.mul_one]
  have le : 2^exponent k ≤ 2^exponent k * seed k := Nat.le_mul_of_pos_right _ (by omega)
  omega

private theorem halve (e : Bool) (bad : Nat → Bool) (n p : Nat) :
    guarded e bad (2^(p+1)*n) = 2^p*n := by
  rw [Nat.pow_succ', Nat.mul_assoc, guarded_even _ _ _ (Nat.mul_mod_right _ _),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private theorem halve_all (e : Bool) (bad : Nat → Bool) (n p : Nat) :
    run (guarded e bad) (2^p*n) p = n := by
  induction p with
  | zero => simp [run]
  | succ p ih => rw [run, halve, ih]

theorem trap_cycle (e : Bool) (bad : Nat → Bool) (k : Nat) (yes : bad k = true) :
    run (guarded e bad) (seed k) (exponent k+1) = seed k := by
  rw [run, trap_step e bad k yes, halve_all]

theorem trapped (e : Bool) (bad : Nat → Bool) (k : Nat) (yes : bad k = true) (t : Nat) :
    1 < run (guarded e bad) (seed k) t := by
  have safe (u p : Nat) : 1 < run (guarded e bad) (2^p*seed k) u := by
    induction u generalizing p with
    | zero =>
      rw [run]
      exact Nat.lt_of_lt_of_le (seed_shape k).1 (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    | succ u ih =>
      cases p with
      | zero => rw [run, Nat.pow_zero, Nat.one_mul, trap_step e bad k yes]; apply ih
      | succ p => rw [run, halve]; apply ih
  simpa using safe t 0

private theorem clean_of_halts (e : Bool) (bad : Nat → Bool) (h : Halts (guarded e bad)) :
    ∀ k, bad k = false := by
  intro k
  cases yes : bad k with
  | false => rfl
  | true =>
    obtain ⟨t, hit⟩ := h (seed k) (Nat.zero_lt_of_lt (seed_shape k).1)
    have := trapped e bad k yes t
    omega

theorem halts_baseline_iff (bad : Nat → Bool) :
    Halts (guarded false bad) ↔ ∀ k, bad k = false := by
  refine ⟨clean_of_halts _ _, fun clean => ?_⟩
  rw [guarded_clear _ _ clean]
  exact baseline_halts

private theorem run_exact (n t : Nat) : run (base true) n t = iterate n t := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih => rw [run, ih]; rfl

theorem halts_exact_iff (bad : Nat → Bool) :
    Halts (guarded true bad) ↔
      (∀ n, 0 < n → ∃ t, iterate n t = 1) ∧ ∀ k, bad k = false := by
  constructor
  · intro h
    have clean := clean_of_halts true bad h
    rw [guarded_clear _ _ clean] at h
    exact ⟨fun n hn => by simpa only [run_exact] using h n hn, clean⟩
  · rintro ⟨all, clean⟩
    rw [guarded_clear _ _ clean]
    intro n hn
    simpa only [run_exact] using all n hn

private theorem step_shift (n k q : Nat) :
    step (n + 2^(k+1)*q) % 2^(k+1) = (step n + 2^k*q) % 2^(k+1) := by
  rw [Nat.pow_succ', Nat.mul_assoc, step_add_two_mul]
  unfold stepScale
  split
  · rw [Nat.one_mul]
  · have split3 : step n + 3 * (2^k*q) = (step n + 2^k*q) + (2 * 2^k)*q := by
      rw [Nat.mul_assoc 2]
      omega
    rw [split3, Nat.add_mul_mod_self_left]

private theorem base_mod8 (e : Bool) (n : Nat) : base e n % 8 = step n % 8 := by
  unfold base
  split
  · rfl
  · split
    · unfold step; split <;> omega
    · split
      · unfold step; split <;> omega
      · rfl

private theorem base_shift (e : Bool) (n k q : Nat) :
    base e (n+2^(k+1)*q) % 2^(k+1) = (base e n + 2^k*q) % 2^(k+1) := by
  by_cases small : k+1 ≤ 3
  · have same (x : Nat) : base e x % 2^(k+1) = step x % 2^(k+1) := by
      have div : 2^(k+1) ∣ 8 := Nat.pow_dvd_pow 2 small
      rw [← Nat.mod_mod_of_dvd _ div, base_mod8, Nat.mod_mod_of_dvd _ div]
    rw [same, step_shift]
    exact Nat.add_mod_eq_add_mod_right _ (same n).symm
  · have same (i : Nat) (le : i ≤ k+1) : (n+2^(k+1)*q) % 2^i = n % 2^i := by
      have div := Nat.pow_dvd_pow 2 le
      rw [← Nat.mod_mod_of_dvd _ div, Nat.add_mul_mod_self_left, Nat.mod_mod_of_dvd _ div]
    have h8 : (n+2^(k+1)*q) % 8 = n % 8 := same 3 (by omega)
    have h16 : (n+2^(k+1)*q) % 16 = n % 16 := same 4 (by omega)
    unfold base
    rw [h8, h16]
    split
    · exact step_shift _ _ _
    · split
      · congr 1; rw [Nat.pow_succ', Nat.mul_assoc]; omega
      · split
        · congr 1; rw [Nat.pow_succ', Nat.mul_assoc]; omega
        · exact step_shift _ _ _

/-- An input change by a multiple of 2^(k+1) shifts the output
by the corresponding multiple of 2^k modulo 2^(k+1). -/
theorem guarded_shift (e : Bool) (bad : Nat → Bool) (n k q : Nat) :
    guarded e bad (n+2^(k+1)*q) % 2^(k+1) = (guarded e bad n + 2^k*q) % 2^(k+1) := by
  have par : (n+2^(k+1)*q)%2 = n%2 := by
    rw [Nat.pow_succ', Nat.mul_assoc, Nat.add_mul_mod_self_left]
  unfold guarded
  rw [par]
  split
  · congr 1; rw [Nat.pow_succ', Nat.mul_assoc]; omega
  · have low := correction_congr bad (n+2^(k+1)*q) n (k+1)
      (Nat.add_mul_mod_self_left _ _ _)
    rw [Nat.add_right_comm (base e n), Nat.add_mod, base_shift, low, ← Nat.add_mod]

private theorem guarded_reduce (e : Bool) (bad : Nat → Bool) (x k : Nat) :
    guarded e bad x % 2^(k+1) =
      guarded e bad (x % 2^(k+2)) % 2^(k+1) := by
  let q := x / 2^(k+2)
  have shift : x % 2^(k+2) + 2^(k+1)*(2*q) = x := by
    rw [← Nat.mul_assoc, ← Nat.pow_succ]
    exact Nat.mod_add_div x _
  have stepEq := guarded_shift e bad (x % 2^(k+2)) k (2*q)
  rw [shift, ← Nat.mul_assoc (2^k), ← Nat.pow_succ, Nat.add_mul_mod_self_left] at stepEq
  exact stepEq

private theorem run_shift (e : Bool) (bad : Nat → Bool) (x y k t q : Nat)
    (same : y % 2^(k+t+1) = (x+2^(k+t)*q) % 2^(k+t+1)) :
    run (guarded e bad) y t % 2^(k+1) =
      (run (guarded e bad) x t + 2^k*q) % 2^(k+1) := by
  induction t generalizing x y with
  | zero => exact same
  | succ t ih =>
    rw [run, run]
    apply ih
    change y % 2^(k+t+2) = (x+2^(k+t+1)*q) % 2^(k+t+2) at same
    rw [guarded_reduce e bad y (k+t), same, ← guarded_reduce, guarded_shift]

/-- At depth t the next input bit flips the next parity. -/
theorem flip (e : Bool) (bad : Nat → Bool) (x t : Nat) :
    run (guarded e bad) (x+2^t) t % 2 =
      (run (guarded e bad) x t + 1) % 2 := by
  simpa using run_shift e bad x (x+2^t) 0 t 1 (by simp)

/-- The same lift leaves every earlier parity unchanged. -/
theorem preserve (e : Bool) (bad : Nat → Bool) (x t i : Nat) (lt : i < t) :
    run (guarded e bad) (x+2^t) i % 2 = run (guarded e bad) x i % 2 := by
  have div := Nat.pow_dvd_pow 2 (show 0+i+1 ≤ t by omega)
  have same : (x+2^t) % 2^(0+i+1) = (x+2^(0+i)*0) % 2^(0+i+1) := by
    rw [Nat.mul_zero, Nat.add_zero x, Nat.add_mod, Nat.mod_eq_zero_of_dvd div, Nat.add_zero,
      Nat.mod_mod]
  simpa using run_shift e bad x (x+2^t) 0 i 0 same

/-- Every binary parity word is realized by an input of the same width,
for either machine and for any choice of the Boolean predicate. -/
theorem parity_realized (e : Bool) (bad word : Nat → Bool) (t : Nat) :
    ∃ x < 2^t, ∀ i < t, run (guarded e bad) x i % 2 = (word i).toNat := by
  induction t with
  | zero => exact ⟨0, by decide, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | succ t ih =>
    obtain ⟨x, width, prev⟩ := ih
    by_cases next : run (guarded e bad) x t % 2 = (word t).toNat
    · refine ⟨x, Nat.lt_trans width (Nat.pow_lt_pow_right (by decide) (by omega)), ?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · exact next
      · exact prev _ lt
    · refine ⟨x+2^t, by rw [Nat.pow_succ]; omega, ?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · rw [flip]
        cases h : word i <;> simp [h] at next ⊢ <;> omega
      · rw [preserve _ _ _ _ _ lt, prev i lt]

/-- On every activated class the odd rule is exactly the Collatz odd
rule plus a fixed offset, so its slope is still 3/2. -/
theorem activated_affine (e : Bool) (bad : Nat → Bool) (k q : Nat) (yes : bad k = true) :
    let n := seed k + 2^(exponent k+2)*q
    guarded e bad n = (3*n+1)/2 + offset k := by
  let n := seed k + 2^(exponent k+2)*q
  have div : 4 ∣ 2^(exponent k+2) := Nat.pow_dvd_pow 2 (show 2 ≤ exponent k+2 by omega)
  have one : n % 4 = 1 := by
    unfold n
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd div q),
      Nat.add_zero, Nat.mod_mod]
    exact (seed_shape k).2
  have sel : Selected n k := by
    have sum : 3*n+1 = (3*seed k+1) + 2^(exponent k+2)*(3*q) := by
      dsimp [n]
      rw [Nat.mul_add, Nat.mul_left_comm 3 (2^(exponent k+2))]
      omega
    unfold Selected
    rw [sum, Nat.add_mul_mod_self_left]
    exact selected_self k
  change guarded e bad n = (3*n+1)/2 + offset k
  rw [guarded, if_neg (by omega : n%2 ≠ 0), base_one _ _ one,
    correction_on_class bad n k sel yes]

end CollatzDyadicGuard
