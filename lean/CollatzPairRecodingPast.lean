import CollatzPairRecodingBridge
import CollatzPairIsolatedPulse
import CollatzPairWindows

/-!
# Boundary digits and delayed responses to an isolated pair label

For a recoding that reads previous labels, the first few output digits may
depend on an arbitrary boundary convention. After excluding all outputs on
or before the pulse, comparison with the seed 7·8^L leaves an equation

    9^a v + value a u = 7·8^(L+1) · value a g.

Here u consists of the a startup bits and g consists of the a delayed
response bits. Reduction modulo 9 reads both words from the right.
-/

namespace CollatzPairRecodingPast
open CollatzPairLocalRecoding CollatzPairRecodingBridge CollatzBalancedPairs

/-- Append the rightmost digit, whose coefficient is 8^n. -/
theorem value_snoc (n : Nat) (f : Nat → Nat) :
    value (n+1) f = 9 * value n f + 8^n * f n := by
  induction n generalizing f with
  | zero => simp [value]
  | succ n ih =>
    rw [value, ih (fun i => f (i+1)), value, Nat.pow_succ 9, Nat.pow_succ 8]
    grind only

private theorem eight_mod (k : Nat) : 8^k % 9 = 1 ∨ 8^k % 9 = 8 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> simp [h]

/-- The scaled pulse coefficient is always two or seven modulo nine. -/
theorem seed_mod (L : Nat) :
    (7 * 8^(L+1)) % 9 = 2 ∨ (7 * 8^(L+1)) % 9 = 7 := by
  rw [Nat.mul_mod]
  rcases eight_mod (L+1) with h | h <;> simp [h]

/-- At any word length, the weighted identity with a coefficient of
two or seven modulo nine forces a zero startup state and two zero words. -/
theorem startup_cancel {u g : Nat → Nat} (a C v : Nat)
    (classC : C % 9 = 2 ∨ C % 9 = 7)
    (bitsU : ∀ t < a, u t ≤ 1) (bitsG : ∀ t < a, g t ≤ 1)
    (eq : 9^a * v + value a u = C * value a g) :
    v = 0 ∧ ∀ t < a, u t = 0 ∧ g t = 0 := by
  induction a with
  | zero => simpa [value] using eq
  | succ a ih =>
    rw [value_snoc, value_snoc, Nat.pow_succ' (m := 9), Nat.mul_assoc,
      Nat.mul_add C, Nat.mul_left_comm C 9] at eq
    have reduced := congrArg (fun x => x % 9) eq
    dsimp only at reduced
    rw [show 9 * (9^a*v) + (9 * value a u + 8^a * u a) =
          8^a * u a + 9 * (9^a * v + value a u) by omega,
      Nat.add_mul_mod_self_left, Nat.add_comm, Nat.add_mul_mod_self_left] at reduced
    have low : u a = 0 ∧ g a = 0 := by
      have hu := bitsU a (by omega)
      have hg := bitsG a (by omega)
      rw [Nat.mul_mod, Nat.mul_mod C, Nat.mul_mod (8^a),
        Nat.mod_eq_of_lt (show u a < 9 by omega),
        Nat.mod_eq_of_lt (show g a < 9 by omega)] at reduced
      rcases eight_mod a with pow | pow <;>
        rcases classC with c | c <;>
        rcases (show g a = 0 ∨ g a = 1 by omega) with d | d <;>
        simp [pow, c, d] at reduced ⊢ <;> omega
    rw [low.1, low.2] at eq
    simp only [Nat.mul_zero, Nat.add_zero] at eq
    obtain ⟨start, earlier⟩ := ih (fun t ht => bitsU t (by omega))
      (fun t ht => bitsG t (by omega)) (by omega)
    refine ⟨start, fun t ht => ?_⟩
    rcases Nat.lt_or_eq_of_le (show t ≤ a by omega) with lt | rfl
    · exact earlier t lt
    · exact low

/-- Specialization to the actual isolated-pulse multiplier. Positive
output states cannot satisfy the boundary identity, for any startup bits. -/
theorem seed_contradiction {u g : Nat → Nat} (a L v : Nat) (pos : 0 < v)
    (bitsU : ∀ t < a, u t ≤ 1) (bitsG : ∀ t < a, g t ≤ 1) :
    9^a * v + value a u ≠ (7 * 8^(L+1)) * value a g := by
  intro eq
  have := (startup_cancel a _ v (seed_mod L) bitsU bitsG eq).1
  omega

/-- Concatenation separates the response up to the pulse from its delay. -/
theorem split_value (r a : Nat) (f : Nat → Nat) :
    value (r+a) f = 9^a * value r f + 8^r * value a (fun t => f (r+t)) := by
  induction a with
  | zero => simp [value]
  | succ a ih =>
    rw [← Nat.add_assoc, value_snoc, ih, value_snoc, Nat.pow_succ']
    grind only [Nat.pow_add]

private theorem binary_value_lt {u : Nat → Nat} (a : Nat) (bits : ∀ t < a, u t ≤ 1) :
    value a u + 8^a ≤ 9^a := by
  induction a with
  | zero => simp [value]
  | succ a ih =>
    have prev := ih (fun t ht => bits t (by omega))
    have last := Nat.mul_le_mul_left (8^a) (bits a (by omega))
    rw [Nat.mul_one] at last
    rw [value_snoc, Nat.pow_succ, Nat.pow_succ]
    omega

/-- No positive, strictly smaller seed can satisfy the two pulse equations
even when the first a bits and the response a clocks after the input pulse
are unconstrained binary words. Here m is the lookahead and L ≥ m. The
normalization h is obtained from the constant left padding, and the pulse
weight equation is supplied by the long right padding. -/
theorem padded_startup_obstruction {u f : Nat → Nat} (a m L v h : Nat)
    (look : m ≤ L) (pos : 0 < v) (descent : v < 7*8^L)
    (bitsU : ∀ t < a, u t ≤ 1) (bitsF : ∀ t < m+1+a, f t ≤ 1)
    (start : 9^a*v + value a u = h*8^(L-m))
    (pulse : h = 7*value (m+1+a) f) : False := by
  have product : 8^m * 8^(L-m) = 8^L := by
    rw [← Nat.pow_add, show m+(L-m) = L by omega]
  have small : 9^a*v + value a u < 9^a*(7*8^L) := by
    have base := binary_value_lt a bitsU
    have positive := Nat.pow_pos (by decide : 0 < 8) (n := a)
    have upper := Nat.mul_le_mul_left (9^a) (show v+1 ≤ 7*8^L by omega)
    rw [Nat.mul_succ] at upper
    omega
  rw [split_value (m+1) a] at pulse
  by_cases zero : value (m+1) f = 0
  · rw [zero, Nat.mul_zero, Nat.zero_add] at pulse
    apply seed_contradiction (u := u) (g := fun t => f (m+1+t)) a L v pos bitsU
      (fun t ht => bitsF _ (by omega))
    rw [start, pulse, Nat.pow_succ 8 m, Nat.pow_succ 8 L, ← product]
    ac_rfl
  · have big := minimum_positive_weight m f (by omega)
    have below : 7*(9^a*8^m) ≤ h := by
      rw [pulse]
      apply Nat.mul_le_mul_left
      exact Nat.le_trans (Nat.mul_le_mul_left _ big) (Nat.le_add_right ..)
    have boom := Nat.mul_le_mul_right (8^(L-m)) below
    have combine : 7*(9^a*8^m)*8^(L-m) = 9^a*(7*8^L) := by
      rw [← product]; ac_rfl
    rw [combine, ← start] at boom
    omega

private theorem zero_weight (s : Nat) {d : Nat → Nat} (z : ∀ j < s, d j = 0) :
    value s d = 0 := by
  induction s with
  | zero => rfl
  | succ k ih => simp [value_snoc, ih (fun j hj => z j (by omega)), z k (by omega)]

private theorem weight_le (s : Nat) {d g : Nat → Nat} (le : ∀ j < s, d j ≤ g j) :
    value s d ≤ value s g := by
  induction s with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [value_snoc, value_snoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih (fun j hj => le j (by omega))))
      (Nat.mul_le_mul_left _ (le _ (by omega)))

/-- No descent is possible from a single isolated input pulse even with
arbitrary startup bits at times below a, and arbitrary response bits from
L-m through L+a. All other full output windows share the same bit b. -/
theorem pulse_blocks_delayed_descent {a m L k : Nat} {w v e f : Nat → Nat} {b : Nat}
    (look : a+m ≤ L) (seed : w 0 = 7*8^L)
    (input : Path w e (L+1+a+k)) (output : Path v f (L+1+a+k))
    (isolated : ∀ i < L+1+a+k, e i = if i=L then 1 else 0)
    (bit : b ≤ 1)
    (left : ∀ i, a ≤ i → i < L-m → f i = b)
    (right : ∀ j < k, f (L+1+a+j) = b)
    (long : (2*(7*(9^a*8^m)))*9^(m+1+a) < 8^k) : w 0 ≤ v 0 := by
  apply Nat.le_of_not_gt
  intro shrinks
  let D := L-m-a
  let Q := 7*(9^a*8^m)
  let r := L-m
  let N := m+1+a
  have before : a+D = r := by dsimp [D,r]; omega
  have last : r+N = L+1+a := by dsimp [r,N]; omega
  have positive (t : Nat) : 0 < 8^t := Nat.pow_pos (by decide)
  have room : a ≤ L+1+a+k := by omega
  have zeroStart (j : Nat) (hj : j < a) : e j = 0 := by
    simp [isolated j (by omega), show j ≠ L by omega]
  have iw := transport (n := a) (fun i hi => input.link i (by omega))
  rw [zero_weight a zeroStart, Nat.add_zero] at iw
  have ov := transport (n := a) (fun i hi => output.link i (by omega))
  have scaled : w a = Q*8^D := by
    apply Nat.eq_of_mul_eq_mul_left (positive a)
    rw [iw, seed]
    have exp : a+(m+D) = L := by dsimp [D]; omega
    have base : 8^a*(8^m*8^D) = 8^L := by rw [← Nat.pow_add, ← Nat.pow_add, exp]
    dsimp [Q]
    rw [← base]
    ac_rfl
  have leftbit := constant_prefix_divides (v := fun j => v (a+j)) (n := D)
    (fun j hj => by simpa [Nat.add_assoc, left (a+j) (by omega) (by omega)]
      using output.link (a+j) (by omega))
  simp only [Nat.add_zero] at leftbit
  obtain ⟨h, hh⟩ := leftbit
  rw [Nat.mul_comm] at hh
  have hpos : 0 < h := by
    have := output.rise a room
    by_cases z : h = 0 <;> simp_all <;> omega
  have bound : h ≤ Q := by
    have maxU := binary_value_lt a (fun j hj => output.bit j (by omega))
    have high := Nat.mul_le_mul_left (9^a) (show v 0+1 ≤ w 0 by omega)
    rw [Nat.mul_succ] at high
    have offset := Nat.mul_le_mul_left (8^a) bit
    rw [Nat.mul_one] at offset
    have comp : 8^a*(v a+b) ≤ 8^a*w a := by
      rw [Nat.mul_add, ov, iw]; omega
    have le := Nat.le_of_mul_le_mul_left comp (positive a)
    rw [scaled, hh] at le
    exact Nat.le_of_mul_le_mul_right le (positive D)
  have init : correction h Q b w v a = 0 := by
    unfold correction
    rw [← Int.natCast_add, ← Int.natCast_mul, ← Int.natCast_mul, scaled, hh,
      Nat.mul_left_comm, Int.sub_self]
  have corr : correction h Q b w v r = 0 := by
    rw [← before]
    apply background_zero_end input output h Q b a D (by omega)
    · intro j hj
      simp [isolated (a+j) (by omega), show a+j ≠ L by dsimp [D] at hj; omega]
    · exact fun j hj => left _ (by omega) (by dsimp [D] at hj; omega)
    · simpa [init] using positive D
  have lim : (h+Q)*9^N < 8^k :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show h+Q ≤ 2*Q by omega)) long
  obtain ⟨_, moment⟩ := pulse_identity input output h Q b r N k bit (by omega) corr
    (fun j hj => by simp [last, isolated (L+1+a+j) (by omega), show L+1+a+j ≠ L by omega])
    (fun j hj => by simpa [last] using right j hj) lim
  have pulseInput : value N (fun j => e (r+j)) = 9^a*8^m := by
    rw [show N = (m+1)+a by rfl, split_value, value_snoc]
    rw [zero_weight m (by intro j hj; simp [isolated (r+j) (by dsimp [r]; omega),
      show r+j ≠ L by dsimp [r]; omega])]
    rw [zero_weight a (by intro j hj; simp [isolated (r+(m+1+j)) (by dsimp [r]; omega),
      show r+(m+1+j) ≠ L by dsimp [r]; omega])]
    simp [show r+m=L by dsimp [r]; omega, isolated L (by omega)]
  unfold pulseWeight at moment
  rw [pulseInput, Int.mul_sub, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul] at moment
  have eq : Q*value N (fun j => f (r+j)) =
      Q*value N (fun _ => b) + h*(9^a*8^m) := by omega
  have spike : 0 < h*(9^a*8^m) := Nat.mul_pos hpos (Nat.mul_pos (Nat.pow_pos (by decide)) (positive m))
  have bg : b = 0 := by
    by_cases z : b = 0
    · exact z
    · have b1 : b = 1 := by omega
      have less := weight_le N (d := fun j => f (r+j)) (g := fun _ => b)
        (fun j hj => by rw [b1]; exact output.bit _ (by omega))
      have := Nat.mul_le_mul_left Q less
      omega
  rw [bg, zero_weight N (fun _ _ => rfl), Nat.mul_zero, Nat.zero_add] at eq
  have pm : h = 7*value N (fun j => f (r+j)) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 9)) (positive m))
    rw [← eq]; dsimp [Q]; ac_rfl
  have initial : 9^a*v 0 + value a f = h*8^(L-m) := by
    rw [bg, Nat.add_zero] at hh
    have exp : a+D=L-m := by dsimp [D]; omega
    rw [← ov, hh, ← exp, Nat.pow_add]; ac_rfl
  apply padded_startup_obstruction (u := f) (f := fun j => f (r+j)) a m L (v 0) h
    (by omega) (by have := output.start; omega) (by omega)
    (fun j hj => output.bit _ (by omega)) (fun j hj => output.bit _ (by dsimp [r]; omega))
    initial pm

/-- Every fixed lookback a and lookahead m admit a single witness shared
by all local rules. Even the first a output bits can be chosen separately
for each input. From time a on, F reads [i-a, i+m] at the original clock.
The input extends m positions beyond the output horizon. -/
theorem no_two_sided_descent (a m : Nat) :
    ∃ (L k : Nat) (w : Nat → Nat), a+m ≤ L ∧ w 0 = 7*8^L ∧
      Path w (fun i => if i=L then 1 else 0) (L+1+a+k+m) ∧
      ∀ (F : (Fin (a+m+1) → Nat) → Nat) (v f : Nat → Nat),
        Path v f (L+1+a+k) →
        (∀ i, a ≤ i → i < L+1+a+k →
          f i = F (fun j => if i-a+j.val=L then 1 else 0)) →
        w 0 ≤ v 0 := by
  let k := (2*(7*(9^a*8^m)))*9^(m+1+a)
  have long : k < 8^k := Nat.lt_pow_self (by decide)
  obtain ⟨L, w, look, seed, hw⟩ := CollatzPairIsolatedPulse.isolated_pulse (a+m) (a+k+m)
  rw [show L+1+(a+k+m) = L+1+a+k+m by omega] at hw
  refine ⟨L, k, w, look, seed, hw, ?_⟩
  intro F v f output rule
  let b := F (fun _ => 0)
  have early (i : Nat) (lo : a ≤ i) (hi : i < L-m) : f i = b := by
    rw [rule i lo (by omega)]
    apply congrArg F
    funext j
    have := j.isLt
    simp [show i-a+j.val ≠ L by omega]
  have late (j : Nat) (hj : j < k) : f (L+1+a+j) = b := by
    rw [rule (L+1+a+j) (by omega) (by omega)]
    apply congrArg F
    funext t
    simp [show L+1+a+j-a+t.val ≠ L by omega]
  have kp : 0 < k := by
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by decide)
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))))
      (Nat.pow_pos (by decide))
  have bit : b ≤ 1 := by
    have hb := output.bit (L+1+a+0) (by omega)
    rwa [late 0 kp] at hb
  have input : Path w (fun i => if i=L then 1 else 0) (L+1+a+k) :=
    ⟨hw.start, fun i hi => hw.bit i (by omega), fun i hi => hw.link i (by omega)⟩
  exact pulse_blocks_delayed_descent look seed input output (fun _ _ => rfl)
    bit early late long

/-! ## Reading the mixed state residue directly -/

open CollatzPairWindows

/-- Only the first a+m entries determine the center residue. The final
entry is available to the local recoding as extra lookahead. -/
private def windowDigits {a m : Nat} (x : Fin (a+m+1) → Nat) (j : Nat) : Nat :=
  if hj : j < a+m then min (x ⟨j, by omega⟩) 1 else 0

private theorem window_bits {a m : Nat} (x : Fin (a+m+1) → Nat) (j : Nat) (hj : j < a+m) :
    windowDigits x j ≤ 1 := by
  simp only [windowDigits, dif_pos hj]
  exact Nat.min_le_right _ _

/-- The mixed residue at the cut with a labels to its left and m to its
right, as recovered from the unique normalized window representative. -/
noncomputable def mixedResidue (a m : Nat) (x : Fin (a+m+1) → Nat) : Nat :=
  (Classical.choose (normal_form (windowDigits x) (a+m) (window_bits x))) a

/-- On every actual finite path, this function of the local labels gives
the center state modulo 9^a·8^m. This also covers zero lookback or lookahead. -/
theorem read_mixed_residue {w e : Nat → Nat} {n : Nat} (path : Path w e n)
    (a m i : Nat) (past : a ≤ i) (room : i+m ≤ n) :
    w i % (9^a * 8^m) =
      mixedResidue a m (fun j => e (i-a+j.val)) := by
  let x : Fin (a+m+1) → Nat := fun j => e (i-a+j.val)
  have digits (j : Nat) (hj : j < a+m) : windowDigits x j = e (i-a+j) := by
    simp [windowDigits, hj, x, Nat.min_eq_left (path.bit (i-a+j) (by omega))]
  have segment : Window (fun t => w (i-a+t)) (windowDigits x) (a+m) := by
    refine ⟨window_bits x, fun t ht => ?_⟩
    rw [digits t ht]
    simpa only [Nat.add_assoc] using path.link (i-a+t) (by omega)
  have c := (Classical.choose_spec (normal_form (windowDigits x) (a+m) (window_bits x))).1
  have atCut := c.residue segment (i := a) (by omega)
  simpa [mixedResidue, modulus, show i-a+a=i by omega, x] using atCut

/-- The same witness defeats rules which inspect both their full label
window and the present state modulo the product 9^a·8^m. -/
theorem no_mixed_residue_descent (a m : Nat) :
    ∃ (L k : Nat) (w : Nat → Nat), a+m ≤ L ∧ w 0 = 7*8^L ∧
      Path w (fun i => if i=L then 1 else 0) (L+1+a+k+m) ∧
      ∀ (F : Nat → (Fin (a+m+1) → Nat) → Nat) (v f : Nat → Nat),
        Path v f (L+1+a+k) →
        (∀ i, a ≤ i → i < L+1+a+k →
          f i = F (w i % (9^a*8^m)) (fun j => if i-a+j.val=L then 1 else 0)) →
        w 0 ≤ v 0 := by
  obtain ⟨L, k, w, look, seed, input, defeat⟩ := no_two_sided_descent a m
  refine ⟨L, k, w, look, seed, input, ?_⟩
  intro F v f output rule
  apply defeat (fun x => F (mixedResidue a m x) x) v f output
  intro i past within
  rw [rule i past within, read_mixed_residue input a m i past (by omega)]

end CollatzPairRecodingPast
