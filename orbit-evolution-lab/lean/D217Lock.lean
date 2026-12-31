import SmallMachineSlow

/-! A local lock certifies a return of low bits. It cannot settle the high part.
The low-bit argument follows SmallMachineFactors.scan_mod and
SmallMachine13814Invariant.scan_truncate, here for any flushing table. -/
namespace D217Lock
open SmallMachineSlow

variable {c : Nat}

private theorem truncate (hf : Flushes c) (n : Nat) (q : State) (x : Nat) :
    scan c q x % 2^n = scan c q (x % 2^n) % 2^n := by
  induction n generalizing q x with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Nat.pow_succ']
    have bit : low (x % (2 * 2^n)) = low x :=
      Fin.ext (Nat.mod_mul_right_mod x 2 (2^n))
    have split (b z : Nat) (hb : b < 2) :
        (b + 2*z) % (2*2^n) = b + 2*(z % 2^n) := by
      rw [Nat.mod_mul, show (b+2*z)%2 = b by omega, show (b+2*z)/2 = z by omega]
    have small : out c q (low x) < 2 := Nat.mod_lt _ (by decide)
    rw [scan_step hf q x, scan_step hf q (x % (2*2^n)), bit,
        Nat.mod_mul_right_div_self, split _ _ small, split _ _ small, ih]

/-- One tick drops one bit. Check both choices of the next input bit.
All still higher bits are irrelevant. -/
theorem step (hf : Flushes c) (k p r x : Nat) (hx : x % 2^k = p)
    (check : tick c p % 2^k = r ∧ tick c (p + 2^k) % 2^k = r) :
    tick c x % 2^k = r := by
  have lower := truncate hf (k+1) 0 x
  rw [Nat.pow_succ'] at lower
  have cut : tick c x % 2^k = tick c (x % (2*2^k)) % 2^k := by
    unfold tick
    rw [← Nat.mod_mul_right_div_self, lower, Nat.mod_mul_right_div_self]
  rw [cut, Nat.mul_comm 2 (2^k), Nat.mod_mul, hx]
  have cases : (x / 2^k) % 2 = 0 ∨ (x / 2^k) % 2 = 1 := by omega
  rcases cases with h | h
  · rw [h, Nat.mul_zero, Nat.add_zero]
    exact check.1
  · rw [h, Nat.mul_one]
    exact check.2

end D217Lock
