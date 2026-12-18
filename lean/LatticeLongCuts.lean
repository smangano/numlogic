import LatticeLongHeight

/-!
# Two pruning rules for negative lattice cycles

At any odd coordinate the first correction in the lap is one. Retaining
only this correction in the affine lower bound gives the odd-row test.
At a maximum of normalized height followed by an active step, the first
step alone bounds the largest initial magnitude by an integer power test.
-/

namespace Lattice2465

variable {n p a : Nat} {z : Fin n → Int}

private theorem odd_lap (closed : orbit z p = z) (hp : 0 < p)
    (ha : activeCount z p = a) (i : Fin n) (odd : z i % 2 = 1) :
    (3 : Int)^a * z i + 3^(a-1) ≤ 2^p * z i := by
  have act : allEven z = false := by
    simp only [allEven, decide_eq_false_iff_not]
    intro even
    have := even i
    omega
  have first : 2 * orbit z 1 i = 3 * z i + 1 := by
    simp only [orbit, C, act, Bool.false_eq_true, ↓reduceIte]
    omega
  have one : activeCount z 1 = 1 := by simp [activeCount, activeAt, orbit, act]
  have rest := active_add z 1 (p-1)
  have back : 1 + (p-1) = p := by omega
  rw [back, ha, one] at rest
  have rem : activeCount (orbit z 1) (p-1) = a-1 := by omega
  have tail := affine_lower (orbit z 1) i (p-1)
  rw [rem, ← orbit_add, back, closed] at tail
  calc
    _ = 3^(a-1) * (3 * z i + 1) := by
        rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc, ← Int.pow_succ,
          show (a-1).succ = a by omega]
    _ = 2 * (3^(a-1) * orbit z 1 i) := by rw [← first]; ac_rfl
    _ ≤ 2 * (2^(p-1) * z i) := Int.mul_le_mul_of_nonneg_left tail (by decide)
    _ = _ := by rw [← Int.mul_assoc, Int.mul_comm 2, ← Int.pow_succ,
        show (p-1).succ = p by omega]

/-- Every odd input on the expanding side must be large enough to pay
for its own first correction, regardless of the remaining branch word. -/
theorem longOdd (h : Least z p) (ha : activeCount z p = a) (expands : 2^p < 3^a)
    (t : Nat) (i : Fin n) (odd : orbit z t i % 2 = 1) :
    3^(a-1) ≤ (3^a - 2^p) * (orbit z t i).natAbs := by
  have shift := (active_shift h.2.1 t).trans ha
  have lap := odd_lap (h.shift t).2.1 h.1 shift i odd
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul, Int.natCast_sub (Nat.le_of_lt expands)]
  have pos := Int.ofNat_lt.mpr expands
  simp only [Int.natCast_pow] at pos ⊢
  change (2 : Int)^p < 3^a at pos
  change (3 : Int)^(a-1) ≤ (3^a - 2^p) * (orbit z t i).natAbs
  calc
    _ ≤ ((3 : Int)^a - 2^p) * (-orbit z t i) := by
      rw [Int.mul_neg, Int.sub_mul]
      omega
    _ ≤ _ := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)

private theorem factor {m x v : Nat} (mx : m ≤ x) (step : 3*x-1 ≤ 2*v) :
    (3*m-1)*x ≤ (2*v)*m := by
  calc
    _ = (3*x)*m - x := by rw [Nat.sub_mul, Nat.one_mul, Nat.mul_right_comm]
    _ ≤ (3*x-1)*m := by rw [Nat.sub_mul, Nat.one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ step

/-- A height-maximizing active input is bounded by comparing the ratio
(3x−1)/x with its value at the first excluded magnitude M+1. -/
theorem longStart {M : Nat} {j : Fin n} (_ha : 0 < a)
    (large : 2^p * (M+1)^a < (3*(M+1)-1)^a) (act : allEven z = false)
    (bound : (orbit z 1 j).natAbs ^ a * 2^(a*1) ≤ (z j).natAbs ^ a * 2^(p*activeCount z 1)) :
    (z j).natAbs ≤ M := by
  have one : activeCount z 1 = 1 := by simp [activeCount, activeAt, orbit, act]
  rw [one, Nat.mul_one, Nat.mul_one, Nat.mul_comm _ (2^a), ← Nat.mul_pow] at bound
  have step : 3 * (z j).natAbs - 1 ≤ 2 * (orbit z 1 j).natAbs := by
    simp only [orbit, C, act, Bool.false_eq_true, ↓reduceIte]
    omega
  apply Nat.le_of_not_gt
  intro gt
  have pos : 0 < (z j).natAbs ^ a := Nat.pow_pos (by omega)
  apply Nat.not_lt_of_ge _ (Nat.mul_lt_mul_of_pos_right large pos)
  calc
    _ = ((3*(M+1)-1)*(z j).natAbs)^a := (Nat.mul_pow _ _ _).symm
    _ ≤ ((2*(orbit z 1 j).natAbs)*(M+1))^a :=
      Nat.pow_le_pow_left (factor gt step) a
    _ = (2*(orbit z 1 j).natAbs)^a * (M+1)^a := Nat.mul_pow _ _ _
    _ ≤ ((z j).natAbs^a * 2^p) * (M+1)^a := Nat.mul_le_mul_right _ bound
    _ = _ := by ac_rfl

end Lattice2465
