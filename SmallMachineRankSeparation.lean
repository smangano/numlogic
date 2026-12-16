import SmallMachineRankBarrier
import SmallMachineRankHigh
import SmallMachineRankCheck

/-!
# A distinction between two five-state machines

An aligned synchronous finite-state comparator can rank every nonterminal
tick of U. For shortcut Collatz every such strict well-founded order
misses arbitrarily long windows, arbitrarily far above the base cases.
-/
namespace SmallMachineRank
open SmallMachineU SmallMachineFiveArithmetic

/-- Given any comparator and any desired horizon, there are arbitrarily
large inputs for which none of the next r states ranks below the input.
All these states, including the endpoint, can be required to exceed B. -/
theorem failed_window {R : Rel} (reg : Regular R ∨ RegularHigh R) (tr : Trans R)
    (wf : WellFounded (Edge R)) (B r : Nat) :
    ∃ x, (∀ i, i ≤ r → B < Nat.repeat (rule false) i x) ∧
      (∀ d, 0 < d → d ≤ r → ¬R x (Nat.repeat (rule false) d x)) := by
  apply Classical.byContradiction
  intro none
  suffices delay : DelayedAbove (rule false) R (r+1) B by
    rcases reg with lo | hi
    · exact no_regular_above lo tr wf delay
    · exact High.collatz_growth.impossible hi tr wf delay
  intro x safe
  apply Classical.byContradiction
  intro bad
  exact none ⟨x,fun i hi => safe i (by omega),
    fun d hd small less => bad ⟨d,hd,by omega,less⟩⟩


/-- Same encoding, same clock, and one change to the carry rule. -/
theorem separation :
    (∃ R : Rel, Ranking U R) ∧ ¬∃ R : Rel, Ranking (rule false) R :=
  ⟨⟨Compare.order,u_ranking⟩,fun ⟨R,h⟩ => no_collatz_ranking R h⟩

/-- Alignment itself matters for U. Lining up the high bits instead
of the low bits makes even adaptive, bounded delays insufficient. -/
theorem alignment :
    (∃ R : Rel, Ranking U R) ∧
    (∀ R : Rel, RegularHigh R → Trans R → WellFounded (Edge R) →
      ∀ r B : Nat, ¬DelayedAbove U R r B) :=
  ⟨⟨Compare.order,u_ranking⟩,fun _ reg tr wf _ _ => High.u_growth.impossible reg tr wf⟩

end SmallMachineRank
