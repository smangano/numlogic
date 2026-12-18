import CollatzMersenneRigidity

/-!
# Rigidity after a negative-anchor shadow

For the normalized pair `(3^d*A-1, A-10)`, a sufficiently large common
cofactor separates unequal affine slopes.  Thus an independent-clock
collision inside the scale window is necessarily an equal-clock affine
identity, with exactly `d` additional odd branches on the second side.
-/

namespace CollatzMersenneAfterShadowRigidity

open CollatzDescent CollatzRunDescent CollatzMersenneRigidity

private theorem scale_le_three_pow (n t h : Nat) (ht : t ≤ h) :
    2^(h-t)*3^oddCount n t ≤ 3^h := by
  calc
    _ ≤ 3^(h-t)*3^t := Nat.mul_le_mul
      (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_right (by decide) (oddCount_le n t))
    _ = _ := by rw [← Nat.pow_add, Nat.sub_add_cancel ht]

/-- Independent-clock rigidity for the post-shadow pair. -/
theorem collision_forces_aligned_slopes (d A i j h : Nat)
    (hi : i ≤ h) (hj : j ≤ h) (large : 10*3^h ≤ A)
    (collision : iterate (3^d*A-1) i = iterate (A-10) j) :
    i = j ∧ oddCount (A-10) j = d + oddCount (3^d*A-1) i := by
  let x := 3^d*A-1
  let y := A-10
  let sx := oddCount x i
  let sy := oddCount y j
  let left := 2^(h-i)*3^(d+sx)
  let right := 2^(h-j)*3^sy
  have Apos : 0 < A := by
    have p : 0 < 10*(3:Nat)^h :=
      Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    omega
  have nine : 9 ≤ A := by
    have ten : 10 ≤ 10*(3:Nat)^h :=
      Nat.le_mul_of_pos_right 10 (Nat.pow_pos (by decide))
    omega
  obtain ⟨c, hc, cSmall⟩ := normalized_affine_tight x i h hi
  obtain ⟨e, he, eSmall⟩ := normalized_affine_tight y j h hj
  have xProductPositive : 0 < 3^d*A :=
    Nat.mul_pos (Nat.pow_pos (by decide)) Apos
  have xShift : x+1 = 3^d*A := by dsimp [x]; omega
  have yShift : y+1 = A-9 := by dsimp [y]; omega
  rw [xShift] at hc
  change 2^h*(iterate x i+1) = 2^(h-i)*3^sx*(3^d*A)+c at hc
  have leadCombine : 2^(h-i)*3^sx*(3^d*A) = left*A := by
    dsimp [left]
    calc
      2^(h-i)*3^sx*(3^d*A) = 2^(h-i)*(3^sx*3^d)*A := by ac_rfl
      _ = 2^(h-i)*3^(d+sx)*A := by
        rw [← Nat.pow_add, Nat.add_comm sx d]
  rw [leadCombine] at hc
  rw [yShift] at he
  change 2^h*(iterate y j+1) = 2^(h-j)*3^sy*(A-9)+e at he
  change 2^h*(iterate x i+1) = left*A+c at hc
  change 2^h*(iterate y j+1) = right*(A-9)+e at he
  have total : left*A+c = right*(A-9)+e := by rw [← hc, ← he, collision]
  have rightBound : right ≤ 3^h := scale_le_three_pow y j h hj
  have splitA : A = (A-9)+9 := by omega
  have splitRight : right*A = right*(A-9)+9*right := by
    calc
      right*A = right*((A-9)+9) := congrArg (right*·) splitA
      _ = right*(A-9)+9*right := by rw [Nat.mul_add]; ac_rfl
  have slope : left = right := by
    rcases Nat.lt_trichotomy left right with less | equal | greater
    · have gap : left*A+A ≤ right*A := by
        calc
          _ = (left+1)*A := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ _ := Nat.mul_le_mul_right A (by omega)
      have balance : left*A+c+9*right = right*A+e := by
        calc
          left*A+c+9*right = (right*(A-9)+e)+9*right := by rw [total]
          _ = right*A+e := by rw [splitRight]; ac_rfl
      have tooSmall : A < 10*3^h := by
        have bound : c+9*right < 10*3^h := by
          have nineBound := Nat.mul_le_mul_left 9 rightBound
          omega
        omega
      omega
    · exact equal
    · have gap : right*A+A ≤ left*A := by
        calc
          _ = (right+1)*A := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ _ := Nat.mul_le_mul_right A (by omega)
      have rightLess : right*(A-9) ≤ right*A := Nat.mul_le_mul_left _ (Nat.sub_le A 9)
      have leftUpper : left*A ≤ right*A+e := by
        calc
          left*A ≤ left*A+c := Nat.le_add_right _ _
          _ = right*(A-9)+e := total
          _ ≤ right*A+e := Nat.add_le_add_right rightLess e
      have Ale : A ≤ e := by omega
      have powLeTenPow : 3^h ≤ 10*3^h :=
        Nat.le_mul_of_pos_left _ (by decide)
      have powLeA : 3^h ≤ A := Nat.le_trans powLeTenPow large
      omega
  have powers := scale_offset_unique 3 0 (h-i) (h-j) (d+sx) sy 0 0
    (by decide) (by decide) (by omega) (by omega) (by simp) (by simp)
    (by simpa using slope)
  change i = j ∧ sy = d + sx
  exact ⟨by omega, by omega⟩

end CollatzMersenneAfterShadowRigidity
