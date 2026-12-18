import CollatzBalancedPairs

/-!
# Integer separation between sums of pair states

For a signed polynomial P let D_t = P(E)w_t, with E the forward shift,
and let a be the sum of its positive coefficients. Then C_t = D_t+a
satisfies 8 C_{t+1} ≤ 9 C_t. Consequently C_t ≤ 7 is a forward
invariant. A positive P(9/8) is incompatible with this invariant on
an infinite path. This gives a gap of 8-a, with no restriction on the
negative coefficients. The companion file CollatzPairCertificate uses a finite version.
-/

namespace CollatzPairGap

open CollatzBalancedPairs

/-- Coefficients are stored in ascending order. -/
def form : List Int → (Nat → Nat) → Nat → Int
  | [], _, _ => 0
  | c :: p, f, t => c * (f t : Int) + form p f (t+1)

def posMass : List Int → Int
  | [] => 0
  | c :: p => max c 0 + posMass p

/-- Integer numerator of P(9/8), using 8^length as denominator. -/
def num : List Int → Int
  | [] => 0
  | c :: p => 8^(p.length+1) * c + 9 * num p

/-- Upper and lower errors when the whole linear form is evaluated
at one common seed. Signs are taken *after* combining coefficients. -/
def upper : List Int → Int
  | [] => 0
  | _ :: p => max (num p) 0 + 8 * upper p

def lower : List Int → Int
  | [] => 0
  | _ :: p => min (num p) 0 + 8 * lower p

variable {w e : Nat → Nat} {n : Nat}

private theorem times_bit (c : Int) (b : Nat) (bit : b ≤ 1) :
    min c 0 ≤ c * (b : Int) ∧ c * (b : Int) ≤ max c 0 := by
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp <;> omega

theorem form_link (h : Path w e n) (p : List Int) (t : Nat)
    (room : t+p.length ≤ n) :
    8 * form p w (t+1) = 9 * form p w t + form p e t ∧
    form p e t ≤ posMass p := by
  induction p generalizing t with
  | nil => simp [form, posMass]
  | cons c p ih =>
    rw [List.length_cons] at room
    obtain ⟨eq, le⟩ := ih (t+1) (by omega)
    have link : 8 * (w (t+1) : Int) = 9 * (w t : Int) + e t := by
      have := h.link t (by omega)
      omega
    have rel := congrArg (fun x => c*x) link
    dsimp only at rel
    rw [Int.mul_add, Int.mul_left_comm c 8, Int.mul_left_comm c 9] at rel
    have := (times_bit c _ (h.bit t (by omega))).2
    rw [form, form, form, posMass]
    omega

/-- After removing the common factor 8^length, the error is a
weighted sum of the bits, each used only once. -/
theorem bounds (h : Path w e n) (p : List Int) (t : Nat)
    (room : t+p.length ≤ n) :
    num p * (w t : Int) + lower p ≤ 8^p.length * form p w t ∧
    8^p.length * form p w t ≤ num p * (w t : Int) + upper p := by
  induction p generalizing t with
  | nil => simp [form, num, lower, upper]
  | cons c p ih =>
    rw [List.length_cons] at room
    obtain ⟨lo, hi⟩ := ih (t+1) (by omega)
    have link : 8 * (w (t+1) : Int) = 9 * (w t : Int) + e t := by
      have := h.link t (by omega)
      omega
    have rel := congrArg (fun x => num p*x) link
    dsimp only at rel
    rw [Int.mul_add, Int.mul_left_comm _ 8, Int.mul_left_comm _ 9] at rel
    obtain ⟨l, u⟩ := times_bit (num p) _ (h.bit t (by omega))
    rw [form, num, lower, upper, List.length_cons, Int.add_mul, Int.mul_add,
      Int.mul_assoc, Int.mul_assoc, Int.pow_succ' (e := p.length), Int.mul_assoc,
      Int.mul_assoc]
    omega

/-- The obstruction can be transported from any cut to any later one. -/
theorem trapped (h : Path w e n) (p : List Int) (i t : Nat)
    (room : i+t+p.length ≤ n) (small : form p w i + posMass p ≤ 7) :
    form p w (i+t) + posMass p ≤ 7 := by
  induction t with
  | zero => exact small
  | succ t ih =>
    have := ih (by omega)
    obtain ⟨link,le⟩ := form_link h p (i+t) (by omega)
    rw [← Nat.add_assoc]
    omega

/-- A finite horizon suffices as soon as the real growth lower bound
beats the worst possible signed digit error. -/
theorem gap_at (h : Path w e n) (p : List Int) (i t : Nat)
    (room : i+t+p.length ≤ n)
    (large : (8:Int)^p.length * (7-posMass p) <
      num p * (w (i+t) : Int) + lower p) :
    8 ≤ form p w i + posMass p := by
  apply Classical.byContradiction
  intro fail
  have small := trapped h p i t room (by omega)
  have bad := Int.mul_le_mul_of_nonneg_left (show form p w (i+t) ≤ 7-posMass p by omega)
    (show (0:Int) ≤ 8^p.length from Int.pow_nonneg (by decide))
  have := (bounds h p (i+t) room).1
  omega

/-- Arbitrarily many negative coefficients are allowed. The threshold
on the right depends only on the sum of the positive coefficients. -/
theorem gap (h : ∀ n, Path w e n) (p : List Int) (pos : 0 < num p) (i : Nat) :
    8 ≤ form p w i + posMass p := by
  let b := (8:Int)^p.length * (7-posMass p) - lower p
  let t := b.toNat
  have rise := (h (i+t)).rise (i+t) (Nat.le_refl _)
  have big : b < (w (i+t) : Int) := by unfold t at *; omega
  have mul := Int.mul_le_mul_of_nonneg_right (show 1 ≤ num p by omega)
    (Int.natCast_nonneg (w (i+t)))
  rw [Int.one_mul] at mul
  apply gap_at (h (i+t+p.length)) p i t (Nat.le_refl _)
  unfold b at big
  omega


/-- The reverse direction also has a sharp integer threshold. Below
8, the corrected difference can never increase through a forward step.
At and above 8, it stays at least 8 through every backward step. -/
theorem threshold {w e : Nat → Nat} {n : Nat} (h : Path w e n)
    (p : List Int) (t : Nat) (room : t+p.length ≤ n) :
    (form p w t + posMass p ≤ 7 → form p w (t+1) ≤ form p w t) ∧
    (8 ≤ form p w (t+1) + posMass p → 8 ≤ form p w t + posMass p) := by
  obtain ⟨link,le⟩ := form_link h p t room
  omega

/-- With few positive terms, strict positivity propagates backwards
on a finite window. -/
theorem compare {w e : Nat → Nat} {n : Nat} (h : Path w e n)
    (p : List Int) (t : Nat) (room : t+p.length ≤ n)
    (small : posMass p ≤ 7) :
    0 < form p w (t+1) → 0 < form p w t := by
  obtain ⟨link,le⟩ := form_link h p t room
  omega

end CollatzPairGap
