import CollatzPairCertificate
import CollatzPairNo11

/-!
# Integer separation on aligned paths without consecutive one labels

A signed sum of the labels is bounded by the maximum weight of a subset
of nonconsecutive indices. This improves the positive-coefficient mass
bound in CollatzPairGap on precisely the paths for which it applies.
-/

namespace CollatzPairNo11Order

open CollatzBalancedPairs CollatzPairGap CollatzPairNo11

/-- When the current index is available, the optimum either skips it,
or takes it and skips the next. The second component forces a skip. -/
def weights : List Int → Int × Int
  | [] => (0, 0)
  | a :: p =>
    let (free, skip) := weights p
    (max free (a + skip), free)

variable {w e : Nat → Nat} {n : Nat}

/-- The two bounds for the value of the signed form on a finite label word. -/
theorem digit_bounds (h : Path w e n) (no : NoAdjacent e n) (p : List Int)
    (t : Nat) (room : t + p.length ≤ n) :
    form p e t ≤ (weights p).1 ∧
    (e t = 0 → form p e t ≤ (weights p).2) := by
  induction p generalizing t with
  | nil => simp [weights, form]
  | cons a p ih =>
    rw [List.length_cons] at room
    obtain ⟨free, skip⟩ := ih (t+1) (by omega)
    rcases (show e t = 0 ∨ e t = 1 by have := h.bit t (by omega); omega) with z | one
    · simp only [form, weights, z, Int.natCast_zero, Int.mul_zero, Int.zero_add]
      exact ⟨Int.le_trans free (Int.le_max_left ..), fun _ => free⟩
    · have next : form p e (t+1) ≤ (weights p).2 := by
        cases p with
        | nil => simp [weights, form]
        | cons b ps =>
          rw [List.length_cons] at room
          exact skip (by have := no t (by omega); omega)
      simp only [form, weights, one, Int.natCast_one, Int.mul_one]
      exact ⟨Int.le_trans (Int.add_le_add_left next a) (Int.le_max_right ..),
        fun impossible => by contradiction⟩

/-- A floor on the initial sum, once a sufficiently large state is reached. -/
theorem gap_at_no11 (h : Path w e n) (no : NoAdjacent e n) (p : List Int) (i t : Nat)
    (room : i+t+p.length ≤ n)
    (large : (8:Int)^p.length * (7-(weights p).1) <
      num p * (w (i+t) : Int) + lower p) :
    8 ≤ form p w i + (weights p).1 := by
  apply Classical.byContradiction
  intro fail
  have small : form p w i + (weights p).1 ≤ 7 := by omega
  have trapped (j : Nat) (hj : j ≤ t) : form p w (i+j) + (weights p).1 ≤ 7 := by
    induction j with
    | zero => simpa using small
    | succ j ih =>
      have old := ih (by omega)
      have room' : i+j+p.length ≤ n := by omega
      have link := (form_link h p (i+j) room').1
      have digits := (digit_bounds h no p (i+j) room').1
      rw [← Nat.add_assoc]
      omega
  have late := trapped t (Nat.le_refl t)
  have prod := Int.mul_le_mul_of_nonneg_left
    (show form p w (i+t) ≤ 7-(weights p).1 by omega)
    (show (0:Int) ≤ 8^p.length from Int.pow_nonneg (by decide))
  have lo := (bounds h p (i+t) room).1
  omega

/-- On an infinite positive no11 path the bound holds at every cut. -/
theorem gap_no11 (h : ∀ n, Path w e n) (no : ∀ n, NoAdjacent e n)
    (p : List Int) (pos : 0 < num p) (i : Nat) :
    8 ≤ form p w i + (weights p).1 := by
  let b := (8:Int)^p.length * (7-(weights p).1) - lower p
  let t := b.toNat
  have rise := (h (i+t)).rise (i+t) (Nat.le_refl _)
  have big : b < (w (i+t) : Int) := by unfold t at *; omega
  have mul := Int.mul_le_mul_of_nonneg_right (show 1 ≤ num p by omega)
    (Int.natCast_nonneg (w (i+t)))
  rw [Int.one_mul] at mul
  apply gap_at_no11 (h (i+t+p.length)) (no _) p i t (Nat.le_refl _)
  unfold b at big
  omega

/-- The three comparisons in the project's 281-pair certificate. -/
theorem certificate_weights :
    (weights CollatzPairCertificate.p).1 = 6 ∧
    (weights CollatzPairCertificate.q).1 = 4 ∧
    (weights CollatzPairCertificate.r).1 = 6 := by decide +kernel

end CollatzPairNo11Order
