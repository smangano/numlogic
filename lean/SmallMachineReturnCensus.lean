import SmallMachineRunCensus
import SmallMachine40554Cycles
import SmallMachine315Price
import SmallMachine315Classification

/-! # Three more repeating tables

The short returns on 40554 and Claude's two-tick price on 315 are
independent proofs. Only the latter transfers by a low-bit projection.
Keep each previous list intact so earlier experiments can be replayed.
-/

namespace SmallMachineReturnCensus
open SmallMachineSlow SmallMachineBound SmallMachineFamilies SmallMachineFactors
open SmallMachinePump (run_add)

/-- Combine the price proof of entry with the earlier classification of
periodic points. Positive seeds reach a listed pair and cannot reach zero. -/
theorem reaches315 (x : Nat) (hx : 0 < x) :
    ∃ t m, 0 < m ∧ (run 315 x t = 3 * 4^m / 5 ∨ run 315 x t = 9 * 4^m / 10) := by
  obtain ⟨i,j,lt,eq⟩ := SmallMachine315Price.cycles.2 x
  have pos (t : Nat) : 0 < run 315 x t := by
    induction t with
    | zero => exact hx
    | succ t ih => exact SmallMachine315.positive _ ih
  have ret : run 315 (run 315 x i) (j-i) = run 315 x i := by
    rw [← run_add, show i+(j-i) = j by omega, ← eq]
  have periodic := (SmallMachine315.periodic_iff _).mp ⟨j-i,by omega,ret⟩
  exact ⟨i, periodic.resolve_left (Nat.ne_of_gt (pos i))⟩

theorem cycles28706 : Cycles 28706 := by
  have factor : Factor 28706 315 1 := checked (28706,315,1) (by decide +kernel)
  apply SmallMachineTableCensus.cycles_of_factor factor
  intro x
  exact ⟨_, fun t => Nat.le_of_lt (SmallMachine315Price.run_bound x t)⟩

def remaining := SmallMachineRunCensus.remaining.filter fun c =>
  ![315,40554].contains (representative c)

def remainingTargets := SmallMachineRunCensus.remainingTargets.filter fun c =>
  ![315,40554].contains c

theorem census_update :
    SmallMachineRunCensus.remaining.filter (fun c => !remaining.contains c) =
      [315,28706,40554] ∧
    SmallMachineRunCensus.remainingTargets.filter (fun c => !remainingTargets.contains c) =
      [315,40554] ∧
    remaining.length = 14 ∧ remainingTargets.length = 12 ∧
    remaining.Nodup ∧ remainingTargets.Nodup ∧
    (∀ c ∈ remaining, representative c ∈ remainingTargets) ∧
    (∀ c ∈ remainingTargets, c ∈ remaining ∧ representative c = c) ∧
    14247 ∈ remainingTargets := by
  decide +kernel

/-- All removals since the 17262 census have universal repetition proofs. -/
theorem all_removed : ∀ c ∈ SmallMachine17262.remaining, c ∉ remaining → Cycles c := by
  intro c hc h
  by_cases prev : c ∈ SmallMachineRunCensus.remaining
  · have mem : c ∈ SmallMachineRunCensus.remaining.filter (fun k => !remaining.contains k) :=
      List.mem_filter.mpr ⟨prev, by simp [h]⟩
    rw [census_update.1] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact SmallMachine315Price.cycles
    · exact cycles28706
    · exact SmallMachine40554.cycles
  exact SmallMachineRunCensus.all_removed c hc prev

end SmallMachineReturnCensus
