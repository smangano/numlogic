import CollatzBalancedPairs
import CollatzPairLocalRecoding

/-!
# Finite integer tests for a recoding of aligned pairs

If the input is zero and the output is the constant bit b, then the
centered scaled difference Q(v+b)-Pw obeys the homogeneous recurrence.
A long constant interval forces a large power of eight into its initial
difference. This applies at either side of an arbitrary finite pulse.
-/

namespace CollatzPairRecodingBridge

open CollatzBalancedPairs CollatzPairLocalRecoding

def correction (P Q b : Nat) (w v : Nat → Nat) (i : Nat) : Int :=
  (Q : Int) * ((v i : Int) + b) - (P : Int) * w i

def pulseWeight (P Q b : Nat) (e f : Nat → Nat) (i m : Nat) : Int :=
  (Q : Int) * ((value m (fun j => f (i+j)) : Int) - value m (fun _ => b))
    - (P : Int) * value m (fun j => e (i+j))

private theorem constant_value (m b : Nat) :
    (value m (fun _ => b) : Int) = ((9^m : Nat) - (8^m : Nat) : Int) * b := by
  induction m with
  | zero => simp [value]
  | succ m ih =>
    simp only [value, Int.natCast_add, Int.natCast_mul, ih, Nat.pow_succ, Int.cast_ofNat_Int]
    grind only

variable {w v e f : Nat → Nat} {n : Nat}

/-- The signed weighted input-output discrepancy on a block, computed from
its two actual path endpoints. -/
theorem telescoping (input : Path w e n) (output : Path v f n)
    (P Q b i m : Nat) (room : i+m ≤ n) :
    (8^m : Nat) * correction P Q b w v (i+m) =
      (9^m : Nat) * correction P Q b w v i + pulseWeight P Q b e f i m := by
  have castBlock {x d : Nat → Nat} (h : Path x d n) :
      (8^m : Nat) * (x (i+m) : Int) =
        (9^m : Nat) * (x i : Int) + value m (fun j => d (i+j)) := by
    have eq := transport (w := fun j => x (i+j)) (e := fun j => d (i+j)) (n := m)
      (fun j hj => by simpa [Nat.add_assoc] using h.link (i+j) (by omega))
    exact_mod_cast (by simpa using eq : 8^m*x (i+m) = 9^m*x i + value m (fun j => d (i+j)))
  have h₁ := castBlock input
  have h₂ := castBlock output
  unfold correction pulseWeight
  rw [constant_value]
  grind only

private theorem local_value_eq {a d : Nat → Nat} (m : Nat)
    (same : ∀ j < m, a j = d j) : value m a = value m d := by
  induction m generalizing a d with
  | zero => rfl
  | succ m ih =>
    simp only [value, same 0 (by omega), ih (a := fun j => a (j+1))
      (d := fun j => d (j+1)) (fun j hj => same _ (by omega))]

private theorem zero_value (m : Nat) : value m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [value, ih]

/-- Along a constant background the centered difference scales exactly. -/
theorem background_transfer (input : Path w e n) (output : Path v f n)
    (P Q b i k : Nat) (room : i+k ≤ n)
    (zeros : ∀ j < k, e (i+j) = 0) (background : ∀ j < k, f (i+j) = b) :
    (8^k : Nat) * correction P Q b w v (i+k) =
      (9^k : Nat) * correction P Q b w v i := by
  have equal := telescoping input output P Q b i k room
  have z := local_value_eq (a := fun j => e (i+j)) (d := fun _ => 0) k zeros
  have bkg := local_value_eq (a := fun j => f (i+j)) (d := fun _ => b) k background
  simp only [pulseWeight, z, zero_value, bkg, Int.sub_self, Int.mul_zero,
    Int.natCast_zero, Int.add_zero] at equal
  exact equal

/-- A constant background of length k forces 8^k to divide the absolute
value of the centered difference at its beginning. -/
theorem background_dvd (input : Path w e n) (output : Path v f n)
    (P Q b i k : Nat) (room : i+k ≤ n)
    (zeros : ∀ j < k, e (i+j) = 0) (background : ∀ j < k, f (i+j) = b) :
    8^k ∣ (correction P Q b w v i).natAbs := by
  have equal := background_transfer input output P Q b i k room zeros background
  have dvd : (↑(8^k : Nat) : Int) ∣ (↑(9^k : Nat) : Int) * correction P Q b w v i :=
    ⟨_, equal.symm⟩
  rw [Int.ofNat_dvd_left, Int.natAbs_mul, Int.natAbs_natCast] at dvd
  exact (Nat.Coprime.pow k k (by decide : Nat.Coprime 8 9)).dvd_of_dvd_mul_left dvd

/-- A sufficiently long background makes any bounded initial correction zero. -/
theorem background_zero (input : Path w e n) (output : Path v f n)
    (P Q b i k : Nat) (room : i+k ≤ n)
    (zeros : ∀ j < k, e (i+j) = 0) (background : ∀ j < k, f (i+j) = b)
    (small : (correction P Q b w v i).natAbs < 8^k) :
    correction P Q b w v i = 0 := by
  have d := background_dvd input output P Q b i k room zeros background
  exact Int.natAbs_eq_zero.mp (by
    by_cases h : (correction P Q b w v i).natAbs = 0
    · exact h
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) d
      omega)

/-- The correction also vanishes at the end of this constant prefix, so
the following pulse begins with exact alignment of the scaled states. -/
theorem background_zero_end (input : Path w e n) (output : Path v f n)
    (P Q b i k : Nat) (room : i+k ≤ n)
    (zeros : ∀ j < k, e (i+j) = 0) (background : ∀ j < k, f (i+j) = b)
    (small : (correction P Q b w v i).natAbs < 8^k) :
    correction P Q b w v (i+k) = 0 := by
  have equal := background_transfer input output P Q b i k room zeros background
  rw [background_zero input output P Q b i k room zeros background small, Int.mul_zero] at equal
  have h := (Int.mul_eq_zero.mp equal).resolve_left
    (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 8) (n := k))))
  exact h

private theorem binary_value_bound {a : Nat → Nat} (m : Nat) (bit : ∀ j < m, a j ≤ 1) :
    value m a ≤ 9^m := by
  induction m generalizing a with
  | zero => simp [value]
  | succ m ih =>
    have t := ih (a := fun j => a (j+1)) (fun j hj => bit _ (by omega))
    have h := Nat.mul_le_mul_left (9^m) (bit 0 (by omega))
    simp only [Nat.mul_one] at h
    rw [value, Nat.pow_succ]
    omega

/-- Binary labels give a seed-independent bound for the absolute pulse weight. -/
theorem weight_bound (input : Path w e n) (output : Path v f n)
    (P Q b i m : Nat) (bit : b ≤ 1) (room : i+m ≤ n) :
    (pulseWeight P Q b e f i m).natAbs ≤ (P+Q)*9^m := by
  have hi := binary_value_bound (a := fun j => e (i+j)) m
    (fun _ hj => input.bit _ (by omega))
  have ho := binary_value_bound (a := fun j => f (i+j)) m
    (fun _ hj => output.bit _ (by omega))
  have hb := binary_value_bound (a := fun _ => b) m (fun _ _ => bit)
  have i' := Nat.mul_le_mul_left P hi
  have o' := Nat.mul_le_mul_left Q ho
  have b' := Nat.mul_le_mul_left Q hb
  unfold pulseWeight
  rw [Int.mul_sub, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul, Nat.add_mul]
  omega

/-- With zero correction at the start of a pulse, a long enough trailing
background forces zero correction at the pulse end and exact equality of the
centered, scaled digit weights. The length test is independent of both seeds. -/
theorem pulse_identity (input : Path w e n) (output : Path v f n)
    (P Q b i m k : Nat) (bit : b ≤ 1) (room : i+m+k ≤ n)
    (initial : correction P Q b w v i = 0)
    (zeros : ∀ j < k, e (i+m+j) = 0) (background : ∀ j < k, f (i+m+j) = b)
    (long : (P+Q)*9^m < 8^k) :
    correction P Q b w v (i+m) = 0 ∧ pulseWeight P Q b e f i m = 0 := by
  have equal := telescoping input output P Q b i m (by omega)
  rw [initial, Int.mul_zero, Int.zero_add] at equal
  have abs := congrArg Int.natAbs equal
  rw [Int.natAbs_mul, Int.natAbs_natCast] at abs
  have scale := Nat.le_mul_of_pos_left (correction P Q b w v (i+m)).natAbs
    (Nat.pow_pos (by decide : 0 < 8) (n := m))
  have bound := weight_bound input output P Q b i m bit (by omega)
  have last := background_zero input output P Q b (i+m) k room zeros background (by omega)
  refine ⟨last, ?_⟩
  rw [last, Int.mul_zero] at equal
  exact equal.symm

private theorem value_mono (m : Nat) {a d : Nat → Nat}
    (le : ∀ j < m, a j ≤ d j) : value m a ≤ value m d := by
  induction m generalizing a d with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left (9^m) (le 0 (by omega)))
      (Nat.mul_le_mul_left 8 (ih (a := fun j => a (j+1)) (d := fun j => d (j+1))
        (fun j hj => le _ (by omega))))

private theorem terminal_one (m : Nat) {a : Nat → Nat}
    (zeros : ∀ j < m, a j = 0) (one : a m = 1) : value (m+1) a = 8^m := by
  induction m generalizing a with
  | zero => simp [value, one]
  | succ m ih =>
    change 9^(m+1)*a 0 + 8*value (m+1) (fun j => a (j+1)) = 8^(m+1)
    rw [ih (a := fun j => a (j+1)) (fun j hj => zeros _ (by omega)) one, zeros 0 (by omega)]
    simp [Nat.pow_succ']

/-- The least positive weight of a word of length m+1 is obtained by
putting its only one in the last position. -/
theorem minimum_positive_weight (m : Nat) (a : Nat → Nat) (active : 0 < value (m+1) a) :
    8^m ≤ value (m+1) a := by
  induction m generalizing a with
  | zero => exact active
  | succ m ih =>
    change 0 < 9^(m+1)*a 0 + 8*value (m+1) (fun j => a (j+1)) at active
    change 8^(m+1) ≤ 9^(m+1)*a 0 + 8*value (m+1) (fun j => a (j+1))
    by_cases z : a 0 = 0
    · rw [z, Nat.mul_zero, Nat.zero_add] at active ⊢
      rw [Nat.pow_succ']
      exact Nat.mul_le_mul_left 8 (ih _ (by omega))
    · have h := Nat.le_mul_of_pos_right (9^(m+1)) (Nat.pos_of_ne_zero z)
      have u := Nat.pow_le_pow_left (by decide : 8 ≤ 9) (m+1)
      omega

/-- A single final input pulse, followed by sufficient input and output
background, already excludes a strictly smaller positive scale P/Q.
The output on the pulse block may be any binary word. -/
theorem terminal_pulse_scale (input : Path w e n) (output : Path v f n)
    (P Q b i m k : Nat) (pos : 0 < P) (bit : b ≤ 1) (room : i+(m+1)+k ≤ n)
    (initial : correction P Q b w v i = 0)
    (before : ∀ j < m, e (i+j) = 0) (one : e (i+m) = 1)
    (zeros : ∀ j < k, e (i+(m+1)+j) = 0)
    (background : ∀ j < k, f (i+(m+1)+j) = b)
    (long : (P+Q)*9^(m+1) < 8^k) : b = 0 ∧ Q ≤ P := by
  have eq := (pulse_identity input output P Q b i (m+1) k bit room initial zeros background long).2
  unfold pulseWeight at eq
  rw [terminal_one m before one, Int.mul_sub, ← Int.natCast_mul, ← Int.natCast_mul,
      ← Int.natCast_mul] at eq
  have posWeight : 0 < P*8^m := Nat.mul_pos pos (Nat.pow_pos (by decide))
  have scaled : Q*value (m+1) (fun j => f (i+j)) =
      Q*value (m+1) (fun _ => b) + P*8^m := by omega
  have bg : b = 0 := by
    by_cases z : b = 0
    · exact z
    · have hb : b = 1 := by omega
      have u := value_mono (m+1) (a := fun j => f (i+j)) (d := fun _ => b)
        (fun j hj => by rw [hb]; exact output.bit _ (by omega))
      have := Nat.mul_le_mul_left Q u
      omega
  rw [bg, zero_value, Nat.mul_zero, Nat.zero_add] at scaled
  have active : 0 < value (m+1) (fun j => f (i+j)) := by
    by_cases z : value (m+1) (fun j => f (i+j)) = 0
    · rw [z, Nat.mul_zero] at scaled
      omega
    · omega
  have le := Nat.mul_le_mul_left Q (minimum_positive_weight m _ active)
  rw [scaled] at le
  exact ⟨bg, Nat.le_of_mul_le_mul_right le (Nat.pow_pos (by decide))⟩

/-- The finite seed family used for an isolated pulse has exactly zero
initial centered difference at its natural pair of integer scales. -/
theorem seed_normalization {w v : Nat → Nat} {i L r b h : Nat} (hr : r ≤ L)
    (seed : w i = 7*8^L) (image : v i+b = h*8^(L-r)) :
    correction h (7*8^r) b w v i = 0 := by
  have scaled : (7*8^r) * (v i+b) = h * w i := by
    rw [seed, image]
    calc
      (7*8^r) * (h*8^(L-r)) = h * (7*(8^r*8^(L-r))) := by ac_rfl
      _ = h * (7*8^L) := by rw [← Nat.pow_add, show r+(L-r) = L by omega]
  unfold correction
  rw [← Int.natCast_add, ← Int.natCast_mul, ← Int.natCast_mul, scaled, Int.sub_self]

/-- A bounded correction before the left padding and sufficient right
padding force the centered pulse-weight identity on two finite paths. -/
theorem padded_pulse_identity (input : Path w e n) (output : Path v f n)
    (P Q b i r m k : Nat) (bit : b ≤ 1) (room : i+r+m+k ≤ n)
    (leftZero : ∀ j < r, e (i+j) = 0) (leftBackground : ∀ j < r, f (i+j) = b)
    (small : (correction P Q b w v i).natAbs < 8^r)
    (rightZero : ∀ j < k, e (i+r+m+j) = 0)
    (rightBackground : ∀ j < k, f (i+r+m+j) = b)
    (long : (P+Q)*9^m < 8^k) :
    correction P Q b w v (i+r+m) = 0 ∧ pulseWeight P Q b e f (i+r) m = 0 := by
  exact pulse_identity input output P Q b (i+r) m k bit room
    (background_zero_end input output P Q b i r (by omega) leftZero leftBackground small)
    rightZero rightBackground long

end CollatzPairRecodingBridge
