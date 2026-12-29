import SixthWords
import OELGroupingGuardPrefixes
import SmallMachineRemainder

/-!
# Three starting states of the same scanner

Relabeling includes the zero-input flush. On rows of at least two bits
the raw scan always leaves a nonzero result, so dropping the low output
bit changes the raw alternatives +2 and −1 to +1 and −2. Below that
width we need only an upper bound for a single crossing.
-/

namespace Sixth1494
open SmallMachineSlow SmallMachineRemainder SmallMachine1494Top
open Guarded1494 OELGrouping.Exclusions

theorem scanner {c : Nat} (hc : c ∈ [1494, 14031, 18015]) : UsesScanner c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact baseScanner
  · have h : SameRows 14031 1494 (· + 1) := by decide +kernel
    exact ⟨1, fun x => congrArg (· / 2) (h.scan_eq 0 x)⟩
  · have h : SameRows 18015 1494 (· + 2) := by decide +kernel
    exact ⟨2, fun x => congrArg (· / 2) (h.scan_eq 0 x)⟩

-- Regression check for the rows where the wide-row argument cannot be used.
example : tick 14031 0 = 1 ∧ tick 14031 1 = 0 ∧ tick 18015 0 = 0 ∧ tick 18015 1 = 0 :=
  by decide +kernel

variable {c : Nat}

private theorem wide (hs : UsesScanner c) {x : Nat} (hx : 2 ≤ width x) :
    width (tick c x) = width x + 1 ∨ width (tick c x) + 2 = width x := by
  obtain ⟨q, hq⟩ := hs
  have pos : x ≠ 0 := by intro e; rw [e, width_zero] at hx; omega
  have move := (scan_move pos q).1
  have nz : scan 1494 q x ≠ 0 := by
    intro e
    rw [e, width_zero] at move
    omega
  rw [hq]
  have := width_step nz
  omega

/-- Small rows can move differently, in particular 14031 exchanges 0 and 1. -/
theorem crossing (hs : UsesScanner c) (x : Nat) (hx : SmallMachineRegular.width x < 143) :
    SmallMachineRegular.width (tick c x) ≤ 143 := by
  rw [digits] at hx ⊢
  by_cases two : 2 ≤ width x
  · have := wide hs two
    omega
  obtain ⟨q, hq⟩ := hs
  have small : x < 2^1 := width_le_iff.mp (by omega)
  rw [hq]
  exact (by decide +kernel : ∀ (q : State) (v : Fin 2),
    width (scan 1494 q v.val / 2) ≤ 143) q ⟨x, small⟩

theorem alphabet (hs : UsesScanner c) : AlphabetFrom c 143 moves := by
  intro x hx
  rw [digits] at hx
  rw [signed]
  rcases wide hs (x := x) (by omega) with e | e
  · exact List.mem_cons.mpr (.inl (by omega))
  · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (by omega)))

end Sixth1494
