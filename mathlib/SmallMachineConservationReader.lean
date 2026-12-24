import SmallMachineConservationAverage

/-!
# Bit-preserving scans and real-valued readers

S1 and S2 were proposed by Claude on the numlogic board, 24 December 2026,
13:57 UTC. A scan writes one bit at each input position, including on
the zero tail. Only the tick drops the first written bit. A reader
prices the canonical word, never its high padding.
-/
namespace SmallMachineConservation
open SmallMachineSlow (Bit low)
open SmallMachineRegular (width)
noncomputable section

/-- The law at zero enforces consistency with processing extra high zeros.
The full scan can output a nonempty word on a zero tail. -/
structure Scanner (Q : Type) where
  start : Q
  step : Q → Bit → Q
  emit : Q → Bit → Bit
  scan : Q → ℕ → ℕ
  rule : ∀ q b x, scan q (2*x+b.val) = 2 * scan (step q b) x + (emit q b).val
  keeps : ∀ q, emit q 0 ≠ emit q 1

/-- A deterministic low-first weighted reader with an end charge. -/
structure Reader (R : Type) where
  start : R
  step : R → Bit → R
  pay : R → Bit → ℝ
  finish : R → ℝ

variable {Q R : Type}

namespace Scanner
variable (S : Scanner Q)

def tick (x : ℕ) := S.scan S.start x / 2

def FlushBound (c : ℕ) : Prop := ∀ q, S.scan q 0 < 2^c

theorem tick_bit (b : Bit) (x : ℕ) :
    S.tick (2*x+b.val) = S.scan (S.step S.start b) x := by
  rw [tick, S.rule]
  omega

theorem either_order (q : Q) :
    (S.emit q 0 = 0 ∧ S.emit q 1 = 1) ∨ (S.emit q 0 = 1 ∧ S.emit q 1 = 0) := by
  exact (show ∀ a b : Bit, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) by
    decide) _ _ (S.keeps q)

theorem scan_lt {c : ℕ} (hc : S.FlushBound c) (q : Q) (n x : ℕ)
    (hx : x < 2^n) : S.scan q x < 2^(n+c) := by
  induction n generalizing q x with
  | zero =>
    simp only [Nat.pow_zero] at hx
    rw [show x = 0 by omega, Nat.zero_add]
    exact hc q
  | succ n ih =>
    rw [Nat.pow_succ] at hx
    have h := ih (S.step q (low x)) (x/2) (by omega)
    have eq := S.rule q (low x) (x/2)
    rw [show 2*(x/2) + (low x).val = x by change 2*(x/2) + x%2 = x; omega] at eq
    rw [eq, show n.succ + c = n+c+1 by omega, Nat.pow_succ]
    omega

theorem tick_lt {c : ℕ} (hc : S.FlushBound c) (n x : ℕ) (hx : x < 2^(n+1)) :
    S.tick x < 2^(n+c) := by
  rw [tick]
  have h := S.scan_lt hc S.start _ _ hx
  rw [show n+1+c = n+c+1 by omega, Nat.pow_succ] at h
  omega

end Scanner

namespace Reader
variable (P : Reader R)

/-- The price of zero is just its end charge. -/
def price (r : R) (x : ℕ) : ℝ :=
  if x = 0 then P.finish r
  else P.pay r (low x) + price (P.step r (low x)) (x/2)
termination_by x
decreasing_by omega

def value (x : ℕ) : ℝ := P.price P.start x

structure Bounded (W : ℝ) : Prop where
  pay : ∀ r b, |P.pay r b| ≤ W
  finish : ∀ r, |P.finish r| ≤ W

/-- Read exactly n bits even when x has fewer or more. No end charge. -/
def frame (r : R) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, x => P.pay r (low x) + frame (P.step r (low x)) n (x/2)

theorem price_bit (r : R) (b : Bit) (x : ℕ) (h : 0 < 2*x+b.val) :
    P.price r (2*x+b.val) = P.pay r b + P.price (P.step r b) x := by
  rw [price, if_neg (by omega), show low (2*x+b.val) = b by
    apply Fin.ext; change (2*x+b.val)%2 = b.val; omega, show (2*x+b.val)/2 = x by omega]

theorem frame_bit (r : R) (b : Bit) (n x : ℕ) :
    P.frame r (n+1) (2*x+b.val) = P.pay r b + P.frame (P.step r b) n x := by
  rw [frame, show low (2*x+b.val) = b by
    apply Fin.ext; change (2*x+b.val)%2 = b.val; omega, show (2*x+b.val)/2 = x by omega]

theorem frame_mod (r : R) (n x : ℕ) :
    P.frame r n (x % 2^n) = P.frame r n x := by
  induction n generalizing r x with
  | zero => rfl
  | succ n ih =>
    rw [frame, frame, Nat.pow_succ, Nat.mod_mul_left_div_self,
      show low (x % (2^n * 2)) = low x by
        apply Fin.ext
        exact Nat.mod_mod_of_dvd x (Nat.dvd_mul_left _ _), ih]

variable {P : Reader R} {W : ℝ}

theorem Bounded.nonneg (h : P.Bounded W) : 0 ≤ W :=
  (abs_nonneg _).trans (h.finish P.start)

theorem Bounded.price_le (h : P.Bounded W) (r : R) (x d : ℕ) (hx : width x ≤ d) :
    |P.price r x| ≤ ((d : ℝ)+1) * W := by
  have hw := h.nonneg
  induction d generalizing r x with
  | zero =>
    rw [show x = 0 by have := SmallMachineRegular.width_pos (x := x); omega,
      price, if_pos rfl]
    simpa using h.finish r
  | succ d ih =>
    rw [price]
    split
    · push_cast
      nlinarith [h.finish r, show 0 ≤ (d : ℝ)*W by positivity]
    · rw [width, if_neg (by assumption)] at hx
      refine (abs_add_le _ _).trans ?_
      push_cast
      linarith [h.pay r (low x), ih (P.step r (low x)) (x/2) (by omega)]

theorem Bounded.frame_step (h : P.Bounded W) (r : R) (n x : ℕ) :
    |P.frame r (n+1) x - P.frame r n x| ≤ W := by
  induction n generalizing r x with
  | zero => simpa [frame] using h.pay r (low x)
  | succ n ih =>
    rw [frame]
    conv_lhs => arg 1; rhs; rw [frame]
    rw [add_sub_add_left_eq_sub]
    exact ih _ _

/-- At most d cells beyond the frame, at most k zeros of padding, and
one end charge. The two kinds of length error never need to be aligned. -/
theorem Bounded.gap (h : P.Bounded W) (r : R) (n x k d : ℕ)
    (hlo : n ≤ width x + k) (hhi : width x ≤ n + d) :
    |P.price r x - P.frame r n x| ≤ ((k : ℝ) + d + 1)*W := by
  have hw := h.nonneg
  induction n generalizing r x k with
  | zero =>
    rw [frame, sub_zero]
    have hp := h.price_le r x d (by omega)
    linarith [show 0 ≤ (k:ℝ) * W by positivity]
  | succ n ih =>
    by_cases hx : x = 0
    · subst x
      rw [width, if_pos rfl] at hlo
      have hk : 0 < k := by omega
      have hp := ih r 0 (k-1) (by omega) (by rw [width, if_pos rfl]; omega)
      rw [Nat.cast_sub hk, Nat.cast_one] at hp
      refine (abs_sub_le _ (P.frame r n 0) _).trans ?_
      linarith [show |P.frame r n 0 - P.frame r (n+1) 0| ≤ W by
        rw [abs_sub_comm]; exact h.frame_step _ _ _]
    · rw [width, if_neg hx] at hlo hhi
      rw [price, if_neg hx, frame, add_sub_add_left_eq_sub]
      exact ih _ _ _ (by omega) (by omega)

end Reader
end
end SmallMachineConservation
