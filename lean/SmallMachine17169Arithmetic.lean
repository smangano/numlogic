import SmallMachineSlow

/-!
# The scalar recurrence for table 17169

This verifies the equations in `notes/17169-prior-art.md` against the
decoded table, including the initial discarded output and the zero tail.
-/

namespace SmallMachine17169
open SmallMachineSlow

def Equations (f : Nat → Nat) : Prop :=
  f 0 = 0 ∧ ∀ n, f (4*n) = 2*f (2*n) ∧ f (4*n+3) = 2*f (2*n) ∧
    f (4*n+1) = 4*f n + 3 ∧ f (4*n+2) = 4*f n + 3

private theorem flushes : Flushes 17169 := by decide +kernel

/-- Read the two low bits in order. Only the second output survives. -/
private theorem pair {x n : Nat} (a b : Bit) (h : x = a.val + 2*(b.val + 2*n)) :
    tick 17169 x = out 17169 (next 17169 0 a) b +
      2 * scan 17169 (next 17169 (next 17169 0 a) b) n := by
  have ha : low x = a := Fin.ext (by change x % 2 = a.val; omega)
  have hb : low (x/2) = b := Fin.ext (by change x/2 % 2 = b.val; omega)
  rw [tick_step flushes, ha, scan_step flushes, hb, show x/2/2 = n by omega]

theorem arithmetic : Equations (tick 17169) := by
  refine ⟨by decide +kernel, fun n => ?_⟩
  have even : tick 17169 (2*n) = scan 17169 1 n := by
    have h : low (2*n) = 0 := Fin.ext (by simp [low])
    rw [tick_step flushes, h, show 2*n/2 = n by omega]
    rfl
  have full : scan 17169 0 n = 1 + 2 * tick 17169 n := by
    have head : ∀ b : Bit, out 17169 0 b = 1 := by decide +kernel
    rw [scan_step flushes, head, tick_step flushes]
  have a : tick 17169 (4*n) = 0 + 2 * scan 17169 1 n := pair 0 0 (by simp; omega)
  have b : tick 17169 (4*n+3) = 0 + 2 * scan 17169 1 n := pair 1 1 (by simp; omega)
  have c : tick 17169 (4*n+1) = 1 + 2 * scan 17169 0 n := pair 1 0 (by simp; omega)
  have d : tick 17169 (4*n+2) = 1 + 2 * scan 17169 0 n := pair 0 1 (by simp; omega)
  omega

theorem unique {f : Nat → Nat} (hf : Equations f) : f = tick 17169 := by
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

end SmallMachine17169
