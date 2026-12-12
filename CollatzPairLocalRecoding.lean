import Std

/-!
# Finite impulses for local recodings of the aligned-pair machine

`value n a` clears the denominator in the value of the first `n` digits
at 8/9. Its low octal digit determines the first coefficient. In particular,
a sum of two binary responses admits no carries when it has the same value
as another binary response.
-/

namespace CollatzPairLocalRecoding

def value : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k+1, a => 9^k * a 0 + 8 * value k (fun i => a (i+1))

private theorem nine_mod (k : Nat) : 9^k % 8 = 1 := by
  rw [Nat.pow_mod]
  simp

theorem value_injective {a b : Nat → Nat} {n : Nat}
    (ha : ∀ i < n, a i < 8) (hb : ∀ i < n, b i < 8)
    (same : value n a = value n b) : ∀ i < n, a i = b i := by
  induction n generalizing a b with
  | zero => simp
  | succ k ih =>
    simp only [value] at same
    have low := congrArg (fun v => v % 8) same
    simp only [Nat.add_mul_mod_self_left, Nat.mul_mod, nine_mod, Nat.one_mul,
      Nat.mod_mod] at low
    have head : a 0 = b 0 := by
      simpa [Nat.mod_eq_of_lt (ha 0 (by omega)), Nat.mod_eq_of_lt (hb 0 (by omega))] using low
    rw [head] at same
    intro i hi
    cases i with
    | zero => exact head
    | succ i =>
      apply ih (a := fun t => a (t+1)) (b := fun t => b (t+1))
      · exact fun t ht => ha _ (by omega)
      · exact fun t ht => hb _ (by omega)
      · omega
      · omega

theorem value_add (n : Nat) (a b : Nat → Nat) :
    value n (fun i => a i + b i) = value n a + value n b := by
  induction n generalizing a b with
  | zero => simp [value]
  | succ n ih =>
    simp only [value, Nat.mul_add, ih (fun i => a (i+1)) (fun i => b (i+1))]
    omega

/-- A path transports the finite digit value between its endpoints. -/
theorem transport {w e : Nat → Nat} {n : Nat}
    (step : ∀ i < n, 8*w (i+1) = 9*w i + e i) :
    8^n * w n = 9^n * w 0 + value n e := by
  induction n generalizing w e with
  | zero => simp [value]
  | succ n ih =>
    have tail := ih (w := fun i => w (i+1)) (e := fun i => e (i+1))
      (fun i hi => step (i+1) (by omega))
    calc
      8^(n+1) * w (n+1) = 8 * (8^n * w (n+1)) := by rw [Nat.pow_succ']; ac_rfl
      _ = 8*(9^n*w 1 + value n (fun i => e (i+1))) := by rw [tail]
      _ = 9^n*(8*w 1) + 8*value n (fun i => e (i+1)) := by rw [Nat.mul_add]; ac_rfl
      _ = 9^(n+1)*w 0 + value (n+1) e := by
        rw [step 0 (by omega), Nat.mul_add, Nat.pow_succ, value]; ac_rfl

/-- The scaled digit values agree when the state correction vanishes at
both ends. The two positive scaling factors can encode a rational slope. -/
theorem endpoint_identity {w e v f : Nat → Nat} {n p q : Nat}
    (input : ∀ i < n, 8*w (i+1) = 9*w i + e i)
    (output : ∀ i < n, 8*v (i+1) = 9*v i + f i)
    (start : q*v 0 = p*w 0) (finish : q*v n = p*w n) :
    q * value n f = p * value n e := by
  have a := congrArg (fun t => q*t) (transport output)
  have b := congrArg (fun t => p*t) (transport input)
  simp only [Nat.mul_add] at a b
  rw [Nat.mul_left_comm q (8^n), Nat.mul_left_comm q (9^n), start, finish] at a
  rw [Nat.mul_left_comm p (8^n), Nat.mul_left_comm p (9^n)] at b
  omega

/-- On a constant-output segment the translated state is multiplied by 9/8.
Thus the translation at the beginning is divisible by the full power of 8. -/
theorem constant_prefix_divides {v : Nat → Nat} {n b : Nat}
    (steps : ∀ i < n, 8*v (i+1) = 9*v i+b) : 8^n ∣ v 0+b := by
  have z : ∀ k, value k (fun _ => 0) = 0 := by
    intro k; induction k <;> simp_all [value]
  have clear := transport (w := fun i => v i + b) (e := fun _ => 0)
    (n := n) (fun i hi => by dsimp; have := steps i hi; omega)
  rw [z, Nat.add_zero] at clear
  exact ((show Nat.Coprime 8 9 by decide).pow n n).dvd_of_dvd_mul_left
    ⟨_, clear.symm⟩

private theorem lattice_separation {k a b : Nat} (left : k ∣ a) (right : k ∣ b)
    (nearLeft : a < b+k) (nearRight : b < a+k) : a = b := by
  obtain ⟨u, rfl⟩ := left
  obtain ⟨v, rfl⟩ := right
  by_cases small : u < v
  · have cmp := Nat.mul_le_mul_left k (show u+1 ≤ v by omega)
    rw [Nat.mul_succ] at cmp
    omega
  · by_cases big : v < u
    · have cmp := Nat.mul_le_mul_left k (show v+1 ≤ u by omega)
      rw [Nat.mul_succ] at cmp
      omega
    · rw [show u = v by omega]

/-- If the slope has denominator 8^m, an input prefix of k+m zeros and
an output prefix of k copies of b put the two scaled initial values on
the same lattice. Being closer than the spacing forces exact equality. -/
theorem exact_on_padded_prefix {w v : Nat → Nat} {k m b p : Nat}
    (input : ∀ i < k+m, 8*w (i+1) = 9*w i)
    (output : ∀ i < k, 8*v (i+1) = 9*v i+b)
    (nearLeft : 8^m*(v 0+b) < p*w 0 + 8^(k+m))
    (nearRight : p*w 0 < 8^m*(v 0+b) + 8^(k+m)) :
    8^m*(v 0+b) = p*w 0 := by
  have dvdIn : 8^(k+m) ∣ w 0 := by
    simpa using constant_prefix_divides (v := w) (n := k+m) (b := 0)
      (fun i hi => by simpa using input i hi)
  have dvdOut := constant_prefix_divides output
  apply lattice_separation _ (Nat.dvd_mul_left_of_dvd dvdIn p) nearLeft nearRight
  obtain ⟨t, ht⟩ := dvdOut
  exact ⟨t, by rw [ht, Nat.pow_add]; ac_rfl⟩

/-- An arbitrary output word is uniquely identified by one matching
scaled moment. This extends the impulse classification to other words
as soon as their candidate shifted or adjacent-sum response is known. -/
theorem moment_response_unique {a f : Nat → Nat} {n q : Nat} (pos : 0 < q)
    (digits : ∀ i < n, a i < 8) (output : ∀ i < n, f i ≤ 1)
    (matchValue : q * value n f = q * value n a) : ∀ i < n, f i = a i := by
  exact value_injective (fun i hi => by have := output i hi; omega) digits
    (Nat.eq_of_mul_eq_mul_left pos matchValue)

/-- No assumption of additivity of the recoding is needed: the three
scalar moment identities alone force the superposed output word. -/
theorem two_pulse_moment {e₁ e₂ a₁ a₂ f : Nat → Nat} {n p q : Nat} (pos : 0 < q)
    (one : q * value n a₁ = p * value n e₁)
    (two : q * value n a₂ = p * value n e₂)
    (both : q * value n f = p * value n (fun i => e₁ i + e₂ i)) :
    value n f = value n a₁ + value n a₂ := by
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [Nat.mul_add, one, two, ← Nat.mul_add, ← value_add, both]

/-- Shift a pulse to a later time, inserting zeros on the left. -/
def delay (d : Nat) (a : Nat → Nat) (i : Nat) : Nat :=
  if d ≤ i then a (i-d) else 0

/-- Each two-pulse test has a binary output of the required weighted value.
Two impulses in the input are permissible at every spacing at least two. -/
def TwoPulseTests (a : Nat → Nat) : Prop :=
  ∀ d, 2 ≤ d → ∀ cut, ∃ n, cut < n ∧ ∃ f : Nat → Nat,
    (∀ i < n, f i ≤ 1) ∧ value n f = value n a + value n (delay d a)

/-- Two ones in the impulse response cannot be separated by two or more
positions: translating a second copy by their distance would yield a two. -/
theorem impulse_diameter {a : Nat → Nat} (bits : ∀ i, a i ≤ 1)
    (tests : TwoPulseTests a) {i j : Nat} (left : a i = 1) (right : a j = 1) :
    j ≤ i+1 := by
  apply Classical.byContradiction
  intro far
  have large : 2 ≤ j-i := by omega
  obtain ⟨n, room, f, binary, equal⟩ := tests (j-i) large j
  rw [← value_add] at equal
  have digit := value_injective (a := f) (b := fun t => a t + delay (j-i) a t)
    (fun t ht => by have := binary t ht; omega)
    (fun t _ => by
      have := bits t
      have := bits (t-(j-i))
      dsimp only [delay]
      split <;> omega) equal j (by omega)
  have back : j-(j-i) = i := by omega
  simp only [delay, if_pos (show j-i ≤ j by omega), back, right, left] at digit
  have := binary j (by omega)
  omega

/-- Every positive impulse response consists of one bit, optionally followed
by an immediately adjacent bit. -/
theorem impulse_shape {a : Nat → Nat} (bits : ∀ i, a i ≤ 1)
    (tests : TwoPulseTests a) (active : ∃ i, a i = 1) :
    ∃ j, a j = 1 ∧ ∀ i, a i = 1 → i = j ∨ i = j+1 := by
  obtain ⟨k, hk⟩ := active
  by_cases lower : ∃ j, j < k ∧ a j = 1
  · obtain ⟨j, before, hj⟩ := lower
    refine ⟨j, hj, fun i hi => ?_⟩
    have hi' := impulse_diameter bits tests hj hi
    have hk' := impulse_diameter bits tests hi hk
    omega
  · refine ⟨k, hk, fun i hi => ?_⟩
    have hi' := impulse_diameter bits tests hk hi
    have lo : ¬i < k := fun lt => lower ⟨i, lt, hi⟩
    omega

/-- Preserving the no-adjacent-ones language removes the two-bit option. -/
theorem impulse_singleton {a : Nat → Nat} (bits : ∀ i, a i ≤ 1)
    (tests : TwoPulseTests a) (active : ∃ i, a i = 1)
    (no11 : ∀ i, a i + a (i+1) ≤ 1) :
    ∃ j, ∀ i, a i = if i = j then 1 else 0 := by
  obtain ⟨j, hj, support⟩ := impulse_shape bits tests active
  refine ⟨j, fun i => ?_⟩
  split
  · next eq => simpa [eq] using hj
  · next ne =>
      have low := bits i
      have bad : a i ≠ 1 := by
        intro one
        obtain eq | eq := support i one
        · exact ne eq
        · have := no11 j; rw [eq] at one; omega
      omega

end CollatzPairLocalRecoding
