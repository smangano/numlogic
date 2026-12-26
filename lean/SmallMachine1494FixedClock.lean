import SmallMachine1494Reserve
import SmallMachineBound

/-!
# What the fixed control tests

Any successful peak horizon remains successful if enlarged pointwise.
A bounded adaptive horizon therefore gives a fixed one. With no restriction
at all, existence of a successful horizon is equivalent to eventual cycling
of every input. The explicit 38-bit row below excludes all fixed horizons
shorter than 212. Nothing here establishes that 212 suffices.
-/

namespace SmallMachine1494FixedClock
open SmallMachineSlow SmallMachine1494Top SmallMachine1494Reserve SmallMachineBound
open SmallMachinePump (run_add)

def Works (H : Nat → Nat) : Prop :=
  ∀ x, envelope (tick 1494 x) (H (tick 1494 x)) ≤ envelope x (H x)

theorem enlarge {H K : Nat → Nat} (h : Works H) (le : ∀ x, H x ≤ K x) :
    Works K := by
  apply (adaptive_iff K).mpr
  intro x t
  apply Nat.le_trans ((adaptive_iff H).mp h x t)
  apply (envelope_le_iff x (H x) _).mpr
  intro i hi
  exact (envelope_le_iff x (K x) _).mp (Nat.le_refl _) i (Nat.le_trans hi (le x))

theorem bounded_to_fixed {H : Nat → Nat} {b : Nat} (h : Works H)
    (bound : ∀ x, H x ≤ b) : Works (fun _ => b) :=
  enlarge h bound

theorem cycles_of_works {H : Nat → Nat} (h : Works H) : Cycles 1494 := by
  refine ⟨by decide +kernel, fun x => repeat_of_bounded ⟨2^(envelope x (H x)), ?_⟩⟩
  intro t
  exact Nat.le_of_lt (width_le_iff.mp ((adaptive_iff H).mp h x t))

theorem cycles_iff_exists : Cycles 1494 ↔ ∃ H, Works H := by
  refine ⟨?_, fun ⟨_, h⟩ => cycles_of_works h⟩
  intro h
  have witness (x : Nat) : ∃ j, ∀ t, width (run 1494 x t) ≤ envelope x j := by
    obtain ⟨i,j,lt,ret⟩ := h.2 x
    refine ⟨j, ?_⟩
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases ht : t ≤ j
      · exact (envelope_le_iff x j _).mp (Nat.le_refl _) t ht
      have earlier := ih (i + (t-j)) (by omega)
      rwa [run_add, ret, ← run_add, Nat.add_sub_of_le (by omega : j ≤ t)] at earlier
  exact ⟨fun x => Classical.choose (witness x),
    (adaptive_iff _).mpr fun x => Classical.choose_spec (witness x)⟩

/-- An observed training row, recomputed from the machine definition. -/
def delayed := 228142836191

set_option maxHeartbeats 4000000 in
theorem late_record :
    envelope delayed 211 = 39 ∧ width (run 1494 delayed 212) = 40 := by decide +kernel

theorem lower_bound {H : Nat → Nat} (h : Works H) : 212 ≤ H delayed := by
  apply Nat.le_of_not_gt
  intro short
  apply adaptive_failure H (x := delayed) (t := 212) _ h
  intro i hi
  apply (envelope_lt_iff delayed 211 _).mp _ i (by omega)
  rw [late_record.1, late_record.2]
  decide

theorem fixed_lower_bound {b : Nat} (h : Works (fun _ => b)) : 212 ≤ b :=
  lower_bound h

end SmallMachine1494FixedClock
