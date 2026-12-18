import CollatzCycleWords

/-! A parity word's affine offset is largest for the all-odd word of
the same length. Bounding it turns a factor-two decrease in the slope
into a strict decrease on the actual orbit above an explicit height. -/

namespace CollatzBlockHandoffOffset

open CollatzCycleWords CollatzDescent

private theorem ones_le_length (w : List Bool) : ones w ≤ w.length := by
  induction w with
  | nil => simp [ones]
  | cons b w ih => cases b <;> simp [ones] <;> omega

/-- After division by the word denominator, its offset is at most
    `(3/2)^length - 1`. -/
theorem offset_bound (w : List Bool) :
    offset w + 2^w.length ≤ 3^w.length := by
  induction w with
  | nil => simp [offset]
  | cons b w ih =>
    have count := Nat.pow_le_pow_right (by decide : 0 < 3) (ones_le_length w)
    cases b <;> simp only [offset, List.length_cons, Nat.pow_succ'] <;> omega

/-- A half-slope word sends every starting integer that realizes it
    and is at least `2*(3/2)^length` strictly below its own start. -/
theorem endpoint_descent (w : List Bool) (x : Nat) (follows : Follows w x)
    (slope : 2 * 3^(ones w) ≤ 2^w.length)
    (height : 2 * 3^w.length ≤ 2^w.length * x) :
    iterate x w.length < x := by
  have eq := (affine_iff w x (iterate x w.length)).mpr ⟨follows, rfl⟩
  have budget := Nat.mul_le_mul_right x slope
  rw [Nat.mul_assoc] at budget
  have bound := offset_bound w
  have denom : 0 < 2^w.length := Nat.pow_pos (by decide)
  have decrease : 2^w.length * iterate x w.length < 2^w.length * x := by omega
  exact Nat.lt_of_mul_lt_mul_left decrease

end CollatzBlockHandoffOffset
