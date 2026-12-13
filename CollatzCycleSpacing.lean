import CollatzCycleWords

/-! Spacing between two positive integer orbit positions with the same
past and future words. The two positions may belong to different orbits. -/

namespace CollatzCycleSpacing

open CollatzDescent CollatzCycleWords

private theorem transport (w : List Bool) {a b x y : Nat}
    (left : Follows w a ∧ iterate a w.length = x)
    (right : Follows w b ∧ iterate b w.length = y) :
    2 ^ w.length * (y - x) = 3 ^ ones w * (b - a) := by
  rw [Nat.mul_sub, (affine_iff w b y).mpr right, (affine_iff w a x).mpr left,
    Nat.add_sub_add_right, Nat.mul_sub]

/-- Shared future bits determine the power of two and a shared past word
determines the power of three dividing the difference of the cut values. -/
theorem cut_divisor (past future : List Bool) {a b x y : Nat}
    (left : Follows past a ∧ iterate a past.length = x)
    (right : Follows past b ∧ iterate b past.length = y)
    (fx : Follows future x) (fy : Follows future y) :
    2 ^ future.length * 3 ^ ones past ∣ y - x := by
  have back := transport past left right
  have front := transport future ⟨fx, rfl⟩ ⟨fy, rfl⟩
  have two := ((by decide : Nat.Coprime 2 3).pow future.length (ones future)).dvd_of_dvd_mul_left
    (show 2 ^ future.length ∣ 3 ^ ones future * (y - x) from ⟨_, front.symm⟩)
  have three := ((by decide : Nat.Coprime 3 2).pow (ones past) past.length).dvd_of_dvd_mul_left
    (show 3 ^ ones past ∣ 2 ^ past.length * (y - x) from ⟨_, back⟩)
  exact ((by decide : Nat.Coprime 2 3).pow future.length (ones past)).mul_dvd_of_dvd_of_dvd two three

/-- Unequal states sharing those windows lie at least one full modulus apart. -/
theorem cut_spacing (past future : List Bool) {a b x y : Nat}
    (left : Follows past a ∧ iterate a past.length = x)
    (right : Follows past b ∧ iterate b past.length = y)
    (fx : Follows future x) (fy : Follows future y) (ordered : x < y) :
    x + 2 ^ future.length * 3 ^ ones past ≤ y := by
  have bound := Nat.le_of_dvd (Nat.sub_pos_of_lt ordered) (cut_divisor past future left right fx fy)
  omega

set_option exponentiation.threshold 1024 in
/-- Integer comparisons for the 886-step example. The window-counting and
height arguments that produce the inputs to these comparisons are on paper. -/
theorem example_886_arithmetic :
    2^886 < 243 * (2^886 - 3^559 : Nat) ∧
    5*327*9*243 < 112000 * (8*4 : Nat) ∧ 112000 < 2^9 * (3^5 : Nat) := by
  decide

end CollatzCycleSpacing
