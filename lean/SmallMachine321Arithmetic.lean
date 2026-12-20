import SmallMachineSlow

/-! # The scalar recurrence for machine 321 -/

namespace SmallMachine321
open SmallMachineSlow

def Equations (f : Nat → Nat) : Prop :=
  f 0 = 0 ∧ ∀ n, f (4*n) = 2*f (2*n) ∧ f (4*n+1) = 4*f n + 2 ∧
    f (4*n+2) = 4*f n + 3 ∧ f (4*n+3) = 4*f n + 2

private theorem flushes : Flushes 321 := by decide +kernel

/-- The first of the two low bits changes the state. Only the second
emission contributes to the tick. -/
private theorem pair {x n : Nat} (a b : Bit) (h : x = a.val + 2*(b.val + 2*n)) :
    tick 321 x = out 321 (next 321 0 a) b +
      2 * scan 321 (next 321 (next 321 0 a) b) n := by
  have ha : low x = a := Fin.ext (by change x % 2 = a.val; omega)
  have hb : low (x/2) = b := Fin.ext (by change x/2 % 2 = b.val; omega)
  rw [tick_step flushes, ha, scan_step flushes, hb, show x/2/2 = n by omega]

theorem arithmetic : Equations (tick 321) := by
  refine ⟨by decide +kernel, fun n => ?_⟩
  have even : tick 321 (2*n) = scan 321 1 n := by
    have h : low (2*n) = 0 := Fin.ext (by simp [low])
    rw [tick_step flushes, h, show 2*n/2 = n by omega]
    rfl
  have full : scan 321 0 n = 1 + 2 * tick 321 n := by
    have head : ∀ b : Bit, out 321 0 b = 1 := by decide +kernel
    rw [scan_step flushes, head, tick_step flushes]
  have a : tick 321 (4*n) = 0 + 2 * scan 321 1 n := pair 0 0 (by simp; omega)
  have b : tick 321 (4*n+1) = 0 + 2 * scan 321 0 n := pair 1 0 (by simp; omega)
  have c : tick 321 (4*n+2) = 1 + 2 * scan 321 0 n := pair 0 1 (by simp; omega)
  have d : tick 321 (4*n+3) = 0 + 2 * scan 321 0 n := pair 1 1 (by simp; omega)
  omega

theorem unique {f : Nat → Nat} (hf : Equations f) : f = tick 321 := by
  funext x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hz : x = 0
    · subst x
      exact hf.1.trans arithmetic.1.symm
    let n := x/4
    have small := ih n (by omega)
    have half := ih (2*n) (by omega)
    have left := hf.2 n
    have right := arithmetic.2 n
    rcases (show x = 4*n ∨ x = 4*n+1 ∨ x = 4*n+2 ∨ x = 4*n+3 by omega)
      with h | h | h | h <;> rw [h] <;> omega

theorem positive (x : Nat) (hx : 0 < x) : 0 < tick 321 x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    let n := x/4
    have eq := arithmetic.2 n
    by_cases h : x = 4*n
    · have half := ih (2*n) (by omega) (by omega)
      rw [h]
      omega
    rcases (show x = 4*n+1 ∨ x = 4*n+2 ∨ x = 4*n+3 by omega)
      with e | e | e <;> rw [e] <;> omega

end SmallMachine321
