import DepthCore
import CollatzDescent
import Mathlib.NumberTheory.Chebyshev

/-!
# The largest covered depth for a state budget

An eligible rank is a comparison, with its actual number of reader
states recorded. We charge all readers, including duplicate entries.
Only distinct positive endpoints need to be compared. No assumption
on cycles or convergence is built into the notion of coverage.
-/

namespace SmallMachineRank.Depth
open CollatzDescent

structure Rank where
  states : ℕ
  cmp : Rel
  ok : Makes states cmp

def cost (rs : List Rank) := (rs.map Rank.states).sum

def per (Q : ℕ) (rs : List Rank) : Prop := ∀ R ∈ rs, R.states ≤ Q
def total (Q : ℕ) (rs : List Rank) : Prop := cost rs ≤ Q
def pair (Q : ℕ) (rs : List Rank) : Prop := rs.length ≤ 2 ∧ per Q rs

/-- Every distinct pair from any positive starting value, through r ticks.
A comparison can be chosen separately for each pair. -/
def Covers (rs : List Rank) (r : ℕ) : Prop :=
  ∀ x t : ℕ, 0 < x → 0 < t → t ≤ r → x ≠ iterate x t →
    ∃ R ∈ rs, R.cmp x (iterate x t)

def Can (P : List Rank → Prop) (r : ℕ) : Prop :=
  ∃ rs, P rs ∧ Covers rs r

/-- We prove finiteness before using this supremum as a maximum. -/
noncomputable def depth (P : List Rank → Prop) : ℕ := sSup {r | Can P r}

theorem total_per {rs : List Rank} {Q : ℕ} (h : total Q rs) : per Q rs := by
  intro R mem
  apply Nat.le_trans _ h
  clear h
  induction rs with
  | nil => contradiction
  | cons S rs ih =>
    have sum : cost (S :: rs) = S.states + cost rs := by simp [cost]
    rw [sum]
    rcases List.mem_cons.mp mem with eq | inside
    · rw [eq]; omega
    · have := ih inside
      omega

/-- The common modulus for readers with at most Q states. -/
theorem divides_lcm {d Q : ℕ} (hd : 0 < d) (le : d ≤ Q) :
    d ∣ Nat.lcmUpto Q :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hd,le⟩)

/-- If no modulus through M sees a gap, their lcm divides the gap. -/
theorem lcm_divides {M g : ℕ} (h : ∀ d : ℕ, 0 < d → d ≤ M → d ∣ g) :
    Nat.lcmUpto M ∣ g := by
  apply Finset.lcm_dvd
  intro d mem
  exact h d (Finset.mem_Icc.mp mem).1 (Finset.mem_Icc.mp mem).2

end SmallMachineRank.Depth
