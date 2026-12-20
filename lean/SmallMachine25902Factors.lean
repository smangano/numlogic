import SmallMachineFamilies

/-! # Exact relations between the three starting phases of table 25902 -/

namespace SmallMachineZeroRuns
open SmallMachineSlow SmallMachineFactors

private theorem factor10257 : Factor 10257 25902 0 :=
  checked (10257,25902,0) (by decide +kernel)

private theorem factor13377 : Factor 13377 25902 1 :=
  checked (13377,25902,1) (by decide +kernel)

theorem tick10257 (x : Nat) : tick 10257 x = tick 25902 x := by
  simpa using factor10257.tick_eq x

theorem run10257 (x t : Nat) : run 10257 x t = run 25902 x t := by
  simpa using factor10257.run_eq x t

/-- The first input always leads to state 1. Its emission on the next
input is the low bit of the tick, including when that input is padding. -/
theorem tick13377 (x : Nat) : tick 13377 x = 2 * tick 25902 (x/2) + 1 := by
  have high : tick 13377 x / 2 = tick 25902 (x/2) := factor13377.tick_eq x
  have bit : tick 13377 x % 2 = 1 := by
    have hf : Flushes 13377 := by decide +kernel
    have hq : ∀ b : Bit, next 13377 0 b = 1 := by decide +kernel
    have ho : ∀ b : Bit, out 13377 1 b = 1 := by decide +kernel
    rw [tick_step hf, hq, scan_step hf, ho]
    omega
  omega

/-- The input can be even at time zero. Every later value is odd. -/
theorem run13377 (x t : Nat) (ht : 0 < t) :
    run 13377 x t = 2 * run 25902 (x/2) t + 1 := by
  cases t with
  | zero => omega
  | succ t =>
    have high : run 13377 x t / 2 = run 25902 (x/2) t := factor13377.run_eq x t
    rw [run, tick13377, high, run]

end SmallMachineZeroRuns
