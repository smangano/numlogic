import SmallMachineSlow

/-!
# Machine 315 on base-four digits

The scanner drops the first emission. For any nonzero low digit
it returns to state 0 after two bits. The first emission on the
remaining input then supplies the high bit of the new low digit.
-/

namespace SmallMachine315
open SmallMachineSlow

def Equations (f : Nat → Nat) : Prop :=
  f 0 = 0 ∧ ∀ u, f (4*u) = 2*f (2*u) ∧
    f (4*u+1) = 4*f u + 2*(1-u%2) ∧
    f (4*u+2) = 4*f u + 2*(1-u%2) + 1 ∧
    f (4*u+3) = 4*f u + 2*(1-u%2)

private theorem flushes : Flushes 315 := by decide +kernel

private theorem pair {x n : Nat} (a b : Bit) (h : x = a.val + 2*(b.val + 2*n)) :
    tick 315 x = out 315 (next 315 0 a) b +
      2 * scan 315 (next 315 (next 315 0 a) b) n := by
  have ha : low x = a := Fin.ext (by change x % 2 = a.val; omega)
  have hb : low (x/2) = b := Fin.ext (by change x/2 % 2 = b.val; omega)
  rw [tick_step flushes, ha, scan_step flushes, hb, show x/2/2 = n by omega]

theorem arithmetic : Equations (tick 315) := by
  refine ⟨by decide +kernel, fun u => ?_⟩
  have even : tick 315 (2*u) = scan 315 1 u := by
    have h : low (2*u) = 0 := Fin.ext (by simp [low])
    rw [tick_step flushes, h, show 2*u/2 = u by omega]
    rfl
  have full : scan 315 0 u = 1-u%2 + 2*tick 315 u := by
    have head : ∀ b : Bit, out 315 0 b = 1-b.val := by decide +kernel
    rw [scan_step flushes, head, tick_step flushes]
    rfl
  have a : tick 315 (4*u) = 0 + 2 * scan 315 1 u := pair 0 0 (by simp; omega)
  have b : tick 315 (4*u+1) = 0 + 2 * scan 315 0 u := pair 1 0 (by simp; omega)
  have c : tick 315 (4*u+2) = 1 + 2 * scan 315 0 u := pair 0 1 (by simp; omega)
  have d : tick 315 (4*u+3) = 0 + 2 * scan 315 0 u := pair 1 1 (by simp; omega)
  omega

theorem unique {f : Nat → Nat} (hf : Equations f) : f = tick 315 := by
  funext x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hz : x = 0
    · subst x
      exact hf.1.trans arithmetic.1.symm
    let u := x/4
    have small := ih u (by omega)
    have half := ih (2*u) (by omega)
    have left := hf.2 u
    have right := arithmetic.2 u
    rcases (show x = 4*u ∨ x = 4*u+1 ∨ x = 4*u+2 ∨ x = 4*u+3 by omega)
      with h | h | h | h <;> rw [h] <;> omega

theorem positive (x : Nat) (hx : 0 < x) : 0 < tick 315 x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    let u := x/4
    have eq := arithmetic.2 u
    by_cases h : x = 4*u
    · have half := ih (2*u) (by omega) (by omega)
      rw [h]
      omega
    have high : u = 0 ∨ 0 < tick 315 u := by
      by_cases hz : u = 0
      · exact Or.inl hz
      exact Or.inr (ih u (by omega) (by omega))
    rcases (show x = 4*u+1 ∨ x = 4*u+2 ∨ x = 4*u+3 by omega)
      with e | e | e <;> rw [e] <;> omega

/-- Projection and the exact low digit, whenever the input digit is nonzero. -/
theorem split_digit (x : Nat) (h : x%4 ≠ 0) :
    tick 315 x / 4 = tick 315 (x/4) ∧
    tick 315 x % 4 = 2*(1-(x/4)%2) + (if x%4 = 2 then 1 else 0) := by
  let u := x/4
  have eq := arithmetic.2 u
  have a : tick 315 x = 4*tick 315 u + 2*(1-u%2) + (if x%4 = 2 then 1 else 0) := by
    rcases (show x = 4*u+1 ∨ x = 4*u+2 ∨ x = 4*u+3 by omega) with e | e | e <;>
      rw [e] <;> split <;> omega
  unfold u at a
  split at a <;> split <;> omega

end SmallMachine315
