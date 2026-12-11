import CollatzHankelGrowth
import CollatzQuadratic

/-!
# When a finite recurrence keeps producing legal weighted bits

For the ordinary shortcut, z' = 6z − 4b and b is either 0 or z.
Adjoin z to an order-r linear register and multiply the whole state by
the common denominator at every step. The Boolean test is homogeneous
quadratic, so (r+1)² successes suffice for an infinite legal continuation.
This file makes no size or integrality assumption on the originating seed
beyond the initial finite data. The separate rigidity step recovers it.
-/

namespace CollatzLinearContinuation

open CollatzHankelBox CollatzHankelGrowth CollatzQuadratic

private theorem add_lin (c : List Int) (u v : Nat → Int) :
    lin c (fun j => u j + v j) = lin c u + lin c v := by
  induction c generalizing u v with
  | nil => simp [lin]
  | cons a c ih =>
    rw [lin, lin, lin, Int.mul_add, ih (fun j => u (j+1)) (fun j => v (j+1))]
    omega

private theorem mul_lin (c : List Int) (a : Int) (u : Nat → Int) :
    lin c (fun j => a * u j) = a * lin c u := by
  induction c generalizing u with
  | nil => simp [lin]
  | cons b c ih =>
    rw [lin, lin, Int.mul_add, Int.mul_left_comm b a, ih (fun j => u (j+1))]

private theorem same_lin (c : List Int) (u v : Nat → Int)
    (h : ∀ j < c.length, u j = v j) : lin c u = lin c v := by
  induction c generalizing u v with
  | nil => rfl
  | cons a c ih =>
    rw [List.length_cons] at h
    rw [lin, lin, h 0 (by omega), ih _ _ (fun j hj => h _ (by omega))]

/-- Scaled companion matrix with one extra coordinate for z. -/
private def advance (r : Nat) (q : Int) (c : List Int) (u : Nat → Int) : Nat → Int
  | 0 => q * (6 * u 0 - 4 * u 1)
  | j+1 => if j+1 < r then q * u (j+2) else lin c (fun k => u (k+1))

private theorem linear (r : Nat) (q : Int) (c : List Int) (pos : 0 < r)
    (len : c.length = r) : Linear (r+1) (advance r q c) := by
  refine ⟨?_,?_,?_⟩
  · intro u v i _
    cases i with
    | zero =>
      simp only [advance]
      rw [← Int.mul_add]
      congr 1
      omega
    | succ j =>
      simp only [advance]
      split
      · exact Int.mul_add _ _ _
      · exact add_lin c (fun k => u (k+1)) (fun k => v (k+1))
  · intro a u i _
    cases i with
    | zero =>
      simp only [advance]
      rw [Int.mul_left_comm 6 a, Int.mul_left_comm 4 a, ← Int.mul_sub, Int.mul_left_comm q a]
    | succ j =>
      simp only [advance]
      split
      · exact Int.mul_left_comm _ _ _
      · exact mul_lin c a (fun k => u (k+1))
  · intro u v h i _
    cases i with
    | zero => simp only [advance, h 0 (by omega), h 1 (by omega)]
    | succ j =>
      simp only [advance]
      split
      · rw [h (j+2) (by omega)]
      · exact same_lin c _ _ (fun k hk => h _ (by omega))

private def trajectory (r : Nat) (q : Int) (c : List Int) (b : Nat → Nat) :
    Nat → Nat → Int
  | 0 => fun j => if j = 0 then 1 else (b (j-1) : Int)
  | i+1 => advance r q c (trajectory r q c b i)

private theorem read_prefix (r n : Nat) (q : Int) (c : List Int) (b : Nat → Nat)
    (len : c.length = r)
    (rule : ∀ i, i+r < n → q * (b (i+r) : Int) = dot c (fun j => b (i+j)))
    (i j : Nat) (hj : j < r) (hi : i+j < n) :
    trajectory r q c b i (j+1) = q^i * (b (i+j) : Int) := by
  induction i generalizing j with
  | zero => simp [trajectory]
  | succ i ih =>
    rw [trajectory, advance]
    split
    · rw [ih (j+1) (by omega) (by omega), Int.pow_succ', Int.mul_assoc,
          show i+1+j = i+(j+1) by omega]
    · rw [show i+1+j = i+r by omega, Int.pow_succ, Int.mul_assoc, rule i (by omega)]
      exact lin_scale _ _ _ _ (fun k hk => ih k (by omega) (by omega))

private theorem scale_step (x i : Nat) :
    (scale false x (i+1) : Int) =
      6 * (scale false x i : Int) - 4 * (forcing false x i : Int) := by
  simp only [scale, factor, forcing, digit, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split <;> simp <;> omega

private theorem read_scale (x r n : Nat) (q : Int) (c : List Int)
    (pos : 0 < r) (len : c.length = r)
    (rule : ∀ i, i+r < n → q * (forcing false x (i+r) : Int) =
      dot c (fun j => forcing false x (i+j)))
    (i : Nat) (hi : i ≤ n) :
    trajectory r q c (forcing false x) i 0 = q^i * (scale false x i : Int) := by
  induction i with
  | zero => simp [trajectory, scale]
  | succ i ih =>
    rw [trajectory, advance, ih (by omega), read_prefix _ _ _ _ _ len rule i 0 pos hi, Nat.add_zero,
      scale_step, Int.mul_left_comm 6, Int.mul_left_comm 4, ← Int.mul_sub,
      Int.pow_succ', Int.mul_assoc]

/-- The signs and magnitudes in the rational register disappear. The
zero test on its output specifies the next factor of the integer scale. -/
private def unitScale (u : Nat → Nat → Int) : Nat → Nat
  | 0 => 1
  | i+1 => if u i 1 = 0 then 6 * unitScale u i else 2 * unitScale u i

private def out (u : Nat → Nat → Int) (i : Nat) :=
  if u i 1 = 0 then 0 else unitScale u i

private theorem unit_pos (u : Nat → Nat → Int) (i : Nat) : 0 < unitScale u i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih => rw [unitScale]; split <;> omega

private theorem output (r : Nat) (q : Int) (c : List Int) (u : Nat → Nat → Int)
    (start : u 0 0 = 1) (step : ∀ i, u (i+1) = advance r q c (u i))
    (legal : ∀ i, u i 1 = 0 ∨ u i 1 = u i 0) (i : Nat) :
    u i 1 = q^i * (out u i : Int) := by
  have scal (t : Nat) : u t 0 = q^t * (unitScale u t : Int) := by
    induction t with
    | zero => simp [unitScale, start]
    | succ t ih =>
      rw [step, advance, unitScale, Int.pow_succ', Int.mul_assoc]
      split
      · next h =>
        rw [h, ih, Int.natCast_mul, Int.mul_left_comm (q^t)]
        simp
      · next h =>
        rw [(legal t).resolve_left h, ih, Int.natCast_mul, Int.mul_left_comm (q^t)]
        simp
        congr 1
        omega
  unfold out
  split
  · next h => simp [h]
  · next h => exact ((legal i).resolve_left h).trans (scal i)

private theorem slots (r : Nat) (q : Int) (c : List Int) (u : Nat → Nat → Int)
    (nz : q ≠ 0) (step : ∀ i, u (i+1) = advance r q c (u i))
    (readout : ∀ i, u i 1 = q^i * (out u i : Int)) (i j : Nat) (hj : j < r) :
    u i (j+1) = q^i * (out u (i+j) : Int) := by
  induction j generalizing i with
  | zero => exact readout i
  | succ j ih =>
    have h := ih (i+1) (by omega)
    rw [step, advance, if_pos hj, Int.pow_succ', Int.mul_assoc,
      show i+1+j = i+(j+1) by omega] at h
    exact Int.eq_of_mul_eq_mul_left nz h

private theorem all_recurs (r : Nat) (q : Int) (c : List Int) (u : Nat → Nat → Int)
    (nz : q ≠ 0) (len : c.length = r) (pos : 0 < r)
    (step : ∀ i, u (i+1) = advance r q c (u i))
    (readout : ∀ i, u i 1 = q^i * (out u i : Int)) (m : Nat) :
    Recurs (out u) r m := by
  refine ⟨q,c,nz,len,fun i _ => ?_⟩
  have h := slots r q c u nz step readout (i+1) (r-1) (by omega)
  rw [step, advance, if_neg (by omega), show i+1+(r-1) = i+r by omega,
    Int.pow_succ, Int.mul_assoc,
    lin_scale c (q^i) (fun j => out u (i+j)) _
      (fun j hj => slots r q c u nz step readout i j (by omega))] at h
  exact Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero nz) h.symm

/-- A short recurrence on the given weighted prefix has an infinite
continuation respecting the exact two branch choices of the T register. -/
theorem continuation (x r n : Nat) (pos : 0 < r)
    (length : (r+1)*(r+1) ≤ n) (recurs : Recurs (forcing false x) r n) :
    ∃ z b : Nat → Nat, z 0 = 1 ∧
      (∀ i, z (i+1) = if b i = 0 then 6*z i else 2*z i) ∧
      (∀ i, b i = 0 ∨ b i = z i) ∧ (∀ m, Recurs b r m) ∧
      ∀ i < n, b i = forcing false x i := by
  obtain ⟨q,c,nz,len,rule⟩ := recurs
  let u := trajectory r q c (forcing false x)
  have step (i : Nat) : u (i+1) = advance r q c (u i) := rfl
  have matchbit (i : Nat) (hi : i < n) : u i 1 = q^i * (forcing false x i : Int) :=
    read_prefix _ _ _ _ _ len rule i 0 pos hi
  have init (i : Nat) (hi : i < (r+1)*(r+1)) : u i 1 = 0 ∨ u i 1 = u i 0 := by
    rw [matchbit i (by omega)]
    have eq : u i 0 = q^i * (scale false x i : Int) :=
      read_scale x r n q c pos len rule i (by omega)
    rw [eq]
    simp only [forcing, digit, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split <;> simp
  have legal := quadratic _ (by omega : 1 < r+1) _ (linear r q c pos len) u step init
  have readout := output r q c u rfl step legal
  refine ⟨unitScale u,out u,rfl,?_,?_,all_recurs r q c u nz len pos step readout,?_⟩
  · intro i
    have h := unit_pos u i
    rw [unitScale, out]
    split <;> simp [Nat.ne_of_gt h]
  · intro i
    unfold out
    split <;> simp
  · intro i hi
    exact Int.natCast_inj.mp (Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero nz)
      ((readout i).symm.trans (matchbit i hi)))

end CollatzLinearContinuation
