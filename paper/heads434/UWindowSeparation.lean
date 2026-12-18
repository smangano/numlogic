import UWindow
import RegularReader
import SmallMachineRankCheck

/-!
# Reading the whole word changes which ranking certificates exist for U

For the same machine and the same class of transitive well-founded
two-tape comparisons, one full-word comparison suffices. No finite family
restricted to the end windows on unequal widths can cover every pair.
Stop on first arrival at 1, to exclude the return from 1 to 2.
-/

namespace SmallMachineRank.Depth.UWindow
open SmallMachineU

/-- The endpoint may be 1. Every earlier value has to be above 1. -/
def BeforeStop (x e : ℕ) : Prop :=
  0 < e ∧ ∀ i < e, 1 < orbit x i

def CoversStopped (rs : List Rank) : Prop :=
  ∀ x e : ℕ, BeforeStop x e → x ≠ orbit x e → ∃ R ∈ rs, R.cmp x (orbit x e)

/-- Transitivity passes a single step certificate to every stopped pair. -/
theorem compare_run {R : Rank} (drop : Drops U R.cmp) (x e : ℕ)
    (run : BeforeStop x e) : R.cmp x (orbit x e) := by
  induction e with
  | zero => exact False.elim (Nat.lt_irrefl _ run.1)
  | succ t ih =>
    have above := run.2 t (Nat.lt_succ_self _)
    have first : 1 < x := run.2 0 (by omega)
    rw [orbit]
    by_cases zero : t = 0
    · subst t
      exact drop x first
    exact R.ok.2.2 x _ _ (by omega) (by omega : 0 < orbit x t)
      (positive (by omega)) (ih ⟨by omega,fun i lt => run.2 i (by omega)⟩)
      (drop _ above)

theorem no_end_cover (rs : List Rank) (ends : ∀ R ∈ rs, SeesEnds R) :
    ¬ CoversStopped rs := by
  intro cover
  obtain ⟨x,e,he,stay,ne,miss⟩ := family_miss rs ends
  obtain ⟨R,mem,hit⟩ := cover x e ⟨he,fun t lt => stay t lt.le⟩ ne
  exact miss R mem hit

/-- A single rank based on end windows cannot even drop on every tick. -/
theorem no_end_drop (R : Rank) (ends : SeesEnds R) : ¬ Drops U R.cmp := by
  intro drop
  apply no_end_cover [R] (by simpa)
  exact fun x e run _ => ⟨R,by simp,compare_run drop x e run⟩

/-- Both sides use the same Rank structure, canonical input convention
and stopping rule. On the left the reader can be synchronous. -/
theorem separation :
    (∃ R : Rank, Regular R.cmp ∧ Drops U R.cmp ∧ CoversStopped [R]) ∧
    (∀ rs : List Rank, (∀ R ∈ rs, SeesEnds R) → ¬ CoversStopped rs) := by
  obtain ⟨reg,tr,drop,wf⟩ := u_ranking
  obtain ⟨R,eq⟩ := regular_reader reg tr wf
  have dec : Drops U R.cmp := eq.symm ▸ drop
  refine ⟨⟨R,eq.symm ▸ reg,dec,?_⟩,no_end_cover⟩
  exact fun x e run _ => ⟨R,by simp,compare_run dec x e run⟩


/-- Samples 6 and 12 from sixteen ones. Both outer windows match, while
the last change of parity of a lit position moves from bit 9 to bit 3.
The formal comparator counts positions from one. -/
theorem example_pair :
    orbit 65535 6 = 2237439 ∧ orbit 2237439 6 = 134744079 ∧
    (Compare.rankKey 2237439).marker = 10 ∧ (Compare.rankKey 134744079).marker = 4 ∧
    Compare.order 2237439 134744079 ∧
    ∀ R : Rank, R.states ≤ 3 → EndsOnly 4 (fun _ => 3) R → ¬R.cmp 2237439 134744079 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold Compare.order Better
    decide +kernel
  intro R budget uses
  have div : Nat.lcmUpto 3 ∣ 6 := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    decide +kernel
  exact reject_pair budget uses (by decide) (by decide +kernel) (by decide) div
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end SmallMachineRank.Depth.UWindow
