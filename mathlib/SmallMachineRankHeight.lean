import SmallMachineRankCheck
import SmallMachineRankLower
import SmallMachineRankOrdinal

/-!
# Sharp height for U and a necessary height for shortcut Collatz

The comparator is a synchronous DFA on two canonical binary inputs.
The lower bounds quantify over all such transitive comparisons on
positive words, including partial orders. No ranking for Collatz is
assumed to exist.
-/

namespace SmallMachineRank
open Ordinal SmallMachineU SmallMachineFiveArithmetic

/-- The specific comparison attains the bound. -/
theorem u_height : height u_ranking.2.2.2 = ω + ω :=
  height_exact _ (u_lower u_ranking.1 u_ranking.2.1 u_ranking.2.2.1) Compare.blocks

/-- Existence and optimality in the same class of rankings. -/
theorem u_minimum :
    (∃ R : Rel, ∃ h : Ranking U R, height h.2.2.2 = ω + ω) ∧
    (∀ R : Rel, ∀ h : Ranking U R, ω + ω ≤ height h.2.2.2) :=
  ⟨⟨Compare.order,u_ranking,u_height⟩,
    fun _ h => height_lower _ (u_lower h.1 h.2.1 h.2.2.1)⟩

/-- The odd branch of rule false is (3x+1)/2. This implication
does not assert convergence, or the existence of an automatic order. -/
theorem collatz_minimum_bound {R : Rel} (h : Ranking (rule false) R) :
    ω + ω ≤ height h.2.2.2 :=
  height_lower _ (collatz_lower h.1 h.2.1 h.2.2.1)

open SmallMachineU.EnvelopeLower SmallMachineRegular

/-- Pointwise bounds retain the size q of the proposed comparator.
Subtraction here is on natural numbers, before casting to ordinals. -/
theorem u_seed_bound {R : Rel} {q : ℕ} (D : DFA Bool q)
    (correct : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y))
    (h : Ranking U R) {n : ℕ} (hn : 2 ≤ n) (hq : q ≤ n) :
    ω + ((n-q : ℕ) : Ordinal) ≤ pointRank h.2.2.2 (2^n-1) := by
  apply above_le_rank
  · apply width_pos.mp
    rw [mersenne_width_input]
    omega
  apply above_at_gap D correct u_unit h.2.1 h.2.2.1 _ _ n
  · rw [u_excursion,mersenne_width_input]
    omega
  rw [u_excursion]
  omega

theorem collatz_seed_bound {R : Rel} {q : ℕ} (D : DFA Bool q)
    (correct : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y))
    (h : Ranking (rule false) R) {d : ℕ} (hd : 2 ≤ d) (hq : q ≤ d) :
    ω + ((d-q : ℕ) : Ordinal) ≤ pointRank h.2.2.2 (2^(2*d)-1) := by
  apply above_le_rank
  · apply width_pos.mp
    rw [mersenne_width_input]
    omega
  have := collatz_excursion d
  apply above_at_gap D correct collatz_unit h.2.1 h.2.2.1 _ _ (2*d)
  · rw [mersenne_width_input]
    omega
  omega

end SmallMachineRank
