import SmallMachineRegular

/-!
# Scanner 17262 on single bits and pairs

The first emission is discarded. On an even input the remaining scan
starts in state 0. On an odd input the next bit emits 1 and leaves the
scan in state 0 or 2. These two states have the same successors but
complementary emissions. This determines the low pair of the result.
-/

namespace SmallMachine17262
open SmallMachineSlow SmallMachineRegular

theorem flushes : Flushes 17262 := by decide +kernel

theorem zero : tick 17262 0 = 0 := by decide +kernel

private theorem full (u : Nat) :
    scan 17262 0 u = 2 * tick 17262 u + u%2 := by
  have head : ∀ b : Bit, out 17262 0 b = b.val := by decide +kernel
  rw [scan_step flushes, head, tick_step flushes]
  change u%2 + _ = _
  omega

private theorem flipped (u : Nat) :
    scan 17262 2 u = 2 * tick 17262 u + (1 - u%2) := by
  have head : ∀ b : Bit, out 17262 2 b = 1 - b.val := by decide +kernel
  have same : ∀ b : Bit, next 17262 2 b = next 17262 0 b := by decide +kernel
  rw [scan_step flushes, head, same, tick_step flushes]
  change 1 - u%2 + _ = _
  omega

theorem even (u : Nat) : tick 17262 (2*u) = 2 * tick 17262 u + u%2 := by
  have h : low (2*u) = 0 := Fin.ext (by simp [low])
  rw [tick_step flushes, h, show 2*u/2 = u by omega]
  exact full u

/-- For a low odd base-four digit, the upper part evolves independently.
The digit swaps between 1 and 3 exactly when the upper part is even. -/
theorem odd (u d : Nat) (hd : d = 1 ∨ d = 3) :
    tick 17262 (4*u+d) = 4 * tick 17262 u + (if u%2 = 0 then 4-d else d) := by
  have h : low (4*u+d) = 1 := Fin.ext (by change (4*u+d)%2 = 1; omega)
  rw [tick_step flushes, h, scan_step flushes, show (4*u+d)/2/2 = u by omega]
  rcases hd with rfl | rfl
  · rw [show low ((4*u+1)/2) = 0 from Fin.ext (by change (4*u+1)/2%2 = 0; omega)]
    change 1 + 2 * scan 17262 2 u = _
    rw [flipped]; split <;> omega
  · rw [show low ((4*u+3)/2) = 1 from Fin.ext (by change (4*u+3)/2%2 = 1; omega)]
    change 1 + 2 * scan 17262 0 u = _
    rw [full]; split <;> omega

theorem positive (x : Nat) (hx : 0 < x) : 0 < tick 17262 x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x%2 = 0
    · have := ih (x/2) (by omega) (by omega)
      rw [show x = 2*(x/2) by omega, even]
      omega
    have hd : x%4 = 1 ∨ x%4 = 3 := by omega
    rw [show x = 4*(x/4)+x%4 by omega, odd _ _ hd]
    split <;> omega

/-- Every even-numbered position in the shortest binary word is a 1.
The empty word satisfies this condition. -/
def EvenOnes (x : Nat) : Prop :=
  ∀ i, 2*i < width x → x.testBit (2*i) = true

theorem empty : EvenOnes 0 := by
  intro i hi
  rw [width, if_pos rfl] at hi
  omega

theorem evenOnes_iff {x : Nat} (hx : 0 < x) :
    EvenOnes x ↔ x%2 = 1 ∧ EvenOnes (x/4) := by
  have bounds (i : Nat) : 2*(i+1) < width x ↔ 2*i < width (x/4) := by
    rw [width, if_neg (by omega), width]
    split
    · rw [show x/4 = 0 by omega, width, if_pos rfl]
      omega
    · rw [show x/2/2 = x/4 by omega]
      omega
  have shift (i : Nat) : x.testBit (2*(i+1)) = (x/4).testBit (2*i) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.testBit_add]
  constructor
  · intro h
    have lowBit := h 0 (by simpa using width_pos.mpr hx)
    simp only [Nat.mul_zero, Nat.testBit_zero, decide_eq_true_eq] at lowBit
    exact ⟨lowBit, fun i hi => (shift i).symm.trans (h (i+1) ((bounds i).mpr hi))⟩
  · rintro ⟨lo,high⟩ (_ | i) hi
    · simp [Nat.testBit_zero, lo]
    · rw [shift]
      exact high i ((bounds i).mp hi)

theorem odd_pair {u d : Nat} (hd : d = 1 ∨ d = 3) :
    EvenOnes (4*u+d) ↔ EvenOnes u := by
  rw [evenOnes_iff (by omega), show (4*u+d)/4 = u by omega]
  exact and_iff_right (by omega)

end SmallMachine17262
