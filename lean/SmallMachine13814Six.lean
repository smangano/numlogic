import SmallMachine13814Block

/-!
# No positive multiple of eight returns after six ticks on 13814

A seven-bit check forces a returning multiple of eight to have seven
low zeros. On this narrower domain halving commutes with six ticks.
The last step is descent on the input, with zero explicitly retained.
-/

namespace SmallMachine13814
open SmallMachineSlow
open SmallMachinePump (run_add)

/-- After t ticks, m output bits depend on at most m+t input bits.
The discarded wire costs one extra bit at each tick. -/
theorem run_low (m t x y : Nat) (h : x % 2^(m+t) = y % 2^(m+t)) :
    run 13814 x t % 2^m = run 13814 y t % 2^m := by
  induction t generalizing m with
  | zero => exact h
  | succ t ih =>
    have same := ih (m+1) (by rw [show m+1+t = m+t.succ by omega]; exact h)
    have raw : scan 13814 0 (run 13814 x t) % 2^(m+1) =
        scan 13814 0 (run 13814 y t) % 2^(m+1) := by
      rw [scan_truncate (m+1) 0 (run 13814 x t), same, ← scan_truncate]
    rw [Nat.pow_succ'] at raw
    rw [run, run, tick, tick, ← Nat.mod_mul_right_div_self, raw,
        Nat.mod_mul_right_div_self]

/-- Exactly one of the sixteen seven-bit residues ending in 000 gives
an even result. The input itself may be arbitrarily long. -/
theorem six_parity (x : Nat) (h : 8 ∣ x) :
    run 13814 x 6 % 2 = 0 ↔ 128 ∣ x := by
  have check : ∀ i : Fin 16, run 13814 (8*i.val) 6 % 2 = 0 ↔ i.val = 0 := by
    decide +kernel
  have eq : run 13814 x 6 % 2 = run 13814 (8*(x%128/8)) 6 % 2 :=
    run_low 1 6 x _ (by change x%128 = 8*(x%128/8)%128; omega)
  rw [eq, check ⟨x%128/8, by omega⟩]
  change x%128/8 = 0 ↔ 128 ∣ x
  omega

/-- C copies an initial zero and remains in C. -/
private theorem doubleC (x : Nat) :
    scan 13814 2 (2*x) = 2 * scan 13814 2 x := by
  rw [scan_step flushes, show low (2*x) = 0 from
        Fin.ext (by change (2*x)%2 = 0; omega), show 2*x/2 = x by omega,
      show out 13814 2 0 = 0 by decide, show next 13814 2 0 = 2 by decide,
      Nat.zero_add]

private def pairC (x : Nat) := scan 13814 2 (scan 13814 2 x)

private theorem doublePair (x : Nat) : pairC (2*x) = 2 * pairC x := by
  rw [pairC, doubleC, doubleC, pairC]

/-- Each pair of ticks consumes two zeros and passes the rest through
two scans from C. With six low zeros, there are three such pairs. -/
theorem six_on_zeros (x : Nat) :
    run 13814 (64*x) 6 =
      scan 13814 2 (scan 13814 2 (scan 13814 2
        (scan 13814 2 (scan 13814 2 (scan 13814 2 x))))) := by
  have four (y : Nat) : pairC (4*y) = 4*pairC y := by
    rw [show 4*y = 2*(2*y) by omega, doublePair, doublePair]; omega
  have pair (y : Nat) : run 13814 (4*y) 2 = pairC y := two_zeros y
  rw [show 64*x = 4*(4*(4*x)) by omega, show 6 = 2+2+2 by rfl,
    run_add, run_add, pair, four, four, pair, four, pair]
  rfl

theorem six_double (x : Nat) :
    run 13814 (128*x) 6 = 2 * run 13814 (64*x) 6 := by
  rw [show 128*x = 64*(2*x) by omega, six_on_zeros, six_on_zeros]
  simp only [doubleC]

/-- The only multiple of eight fixed by the sixth iterate is zero. -/
theorem six_return_iff (x : Nat) (h : 8 ∣ x) :
    run 13814 x 6 = x ↔ x = 0 := by
  constructor
  · induction x using Nat.strongRecOn with
    | ind x ih =>
      intro ret
      by_cases z : x = 0
      · exact z
      have div := (six_parity x h).mp (by rw [ret]; omega)
      obtain ⟨u,rfl⟩ := div
      rw [six_double] at ret
      have small := ih (64*u) (by omega) (by omega) (by omega)
      omega
  · rintro rfl
    decide +kernel

/-- Every phase of every orbit of period dividing six is covered.
The phase may be zero, since 0 and 1 form a two-cycle. -/
theorem six_phase {x : Nat} (h : run 13814 x 6 = x) (t : Nat) :
    run 13814 x t = 0 ∨ ¬ 8 ∣ run 13814 x t := by
  have ret : run 13814 (run 13814 x t) 6 = run 13814 x t := by
    rw [← run_add, Nat.add_comm, run_add, h]
  by_cases div : 8 ∣ run 13814 x t
  · exact .inl ((six_return_iff _ div).mp ret)
  · exact .inr div

/-- Two trailing zeros really occur on a positive returning point. -/
theorem six_sharp : run 13814 948 6 = 948 ∧ 948 % 8 = 4 := by
  decide +kernel

end SmallMachine13814
