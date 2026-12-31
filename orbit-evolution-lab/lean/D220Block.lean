import SmallMachineSlow

/-!
# Finite input prefixes and arbitrary upper tails

Reading a fixed number of low bits fixes the raw emissions on those
wires and the state at which the rest of the scan begins. Dropping the
first emission leaves one fewer fixed output wire.
-/

namespace D220
open SmallMachineSlow

/-- Read exactly n low bits of r, including zeros beyond its highest one.
Return the final scanner state and the unshifted output on those wires. -/
def «prefix» (c : Nat) : State → Nat → Nat → State × Nat
  | q, 0, _ => (q, 0)
  | q, n+1, r =>
    let tail := «prefix» c (next c q (low r)) n (r/2)
    (tail.1, out c q (low r) + 2 * tail.2)

theorem scan_pack {c : Nat} (hf : Flushes c) (q : State) (n r z : Nat)
    (hr : r < 2^n) :
    scan c q (2^n*z + r) =
      2^n * scan c («prefix» c q n r).1 z + («prefix» c q n r).2 := by
  induction n generalizing q r with
  | zero =>
    have hz : r = 0 := by simp only [Nat.pow_zero] at hr; omega
    simp [hz, «prefix»]
  | succ n ih =>
    have prod (a : Nat) : 2^(n+1)*a = 2^n*a*2 := by
      rw [Nat.pow_succ, Nat.mul_right_comm]
    have lo : low (2^(n+1)*z + r) = low r := by
      apply Fin.ext
      change (2^(n+1)*z + r) % 2 = r % 2
      rw [prod]
      omega
    have hi : (2^(n+1)*z + r)/2 = 2^n*z + r/2 := by rw [prod]; omega
    rw [Nat.pow_succ] at hr
    rw [scan_step hf, lo, hi, ih _ _ (by omega), «prefix», prod]
    simp only
    omega

theorem tick_pack {c : Nat} (hf : Flushes c) (m r : Nat) (q : State) (s z : Nat)
    (h : r < 2^(m+1) ∧ («prefix» c 0 (m+1) r).1 = q ∧
      («prefix» c 0 (m+1) r).2/2 = s) :
    tick c (2^(m+1)*z + r) = 2^m * scan c q z + s := by
  unfold tick
  rw [scan_pack hf _ _ _ _ h.1, h.2.1, Nat.pow_succ, Nat.mul_right_comm]
  omega

end D220
