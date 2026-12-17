import SmallMachineRankCone
import CollatzDescent
import CollatzRecodingMath

/-!
# Counting witnesses of missed rank comparisons

A band of larger envelopes forces a failed comparison at some earlier
time. Charge its initial seed to that time and the failing state. If the
starts are still distinct at the end, each such pair is charged once.
-/

namespace SmallMachineRank.HeadCount
open SmallMachineRegular SmallMachineFiveArithmetic Cone

abbrev atTime (x t : Nat) := Nat.repeat (rule false) t x

def Miss (R : Rel) (r B x : Nat) : Prop :=
  (∀ d, d ≤ r → B < atTime x d) ∧ ∀ d, 0 < d → d ≤ r → ¬R x (atTime x d)

def Band (R : Rel) (reward : Nat → Nat) (r B S x : Nat) : Prop :=
  Good R reward x ∧ S + r + width B < width (atTime x S) ∧
  ∀ k, k < r → ¬Good R reward (atTime x (S+k)) ∨
    envelope R reward x < envelope R reward (atTime x (S+k))

variable {R : Rel} {reward : Nat → Nat} {r B S x N M : Nat}

theorem miss_before (tr : Trans R) (start : 0 < S) (band : Band R reward r B S x) :
    ∃ t, t < S ∧ Miss R r B (atTime x t) := by
  induction S using Nat.strongRecOn generalizing x with
  | ind S ih =>
    obtain ⟨good,big,bad⟩ := band
    have safe (d : Nat) (hd : d ≤ r) : B < atTime x d := by
      by_cases before : d ≤ S
      · have h := width_ceiling collatz_unit (atTime x d) (S-d)
        rw [← repeat_add, Nat.add_sub_of_le before] at h
        exact Nat.lt_of_not_ge fun e => by have := width_mono e; unfold atTime at *; omega
      · have h := width_floor collatz_unit (atTime x S) (d-S)
        rw [← repeat_add, Nat.add_sub_of_le (by omega : S ≤ d)] at h
        exact Nat.lt_of_not_ge fun e => by have := width_mono e; unfold atTime at *; omega
    by_cases step : ∃ d, 0 < d ∧ d ≤ r ∧ R x (atTime x d)
    · obtain ⟨d,hd,le,rel⟩ := step
      have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) (safe d le)
      have next := downward tr good pos rel
      have dec := envelope_mono tr good pos rel
      by_cases crossed : S ≤ d
      · have h := bad (d-S) (by omega)
        rw [Nat.add_sub_of_le crossed] at h
        exact False.elim (h.elim (fun no => no next) (Nat.not_lt_of_ge dec))
      have rest : Band R reward r B (S-d) (atTime x d) := by
        refine ⟨next,?_,?_⟩
        · unfold atTime at *
          rw [← repeat_add, Nat.add_sub_of_le (by omega : d ≤ S)]
          omega
        intro k hk
        unfold atTime at *
        rw [← repeat_add, ← Nat.add_assoc, Nat.add_sub_of_le (by omega : d ≤ S)]
        exact (bad k hk).imp_right (Nat.lt_of_le_of_lt dec)
      obtain ⟨u,hu,miss⟩ := ih (S-d) (by omega) (by omega) rest
      exact ⟨d+u,by omega,by unfold atTime; rw [repeat_add]; exact miss⟩
    · exact ⟨0,start,safe,
        fun d hd le rel => step ⟨d,hd,le,rel⟩⟩

/-- The list may cover more failures than necessary and may contain duplicates. -/
theorem count (tr : Trans R) (start : 0 < S) (z : Fin N → Nat)
    (bands : ∀ i, Band R reward r B S (z i))
    (distinct : Function.Injective (fun i => atTime (z i) S))
    (names : Fin M → Nat)
    (cover : ∀ i t, t < S → Miss R r B (atTime (z i) t) →
      ∃ j, atTime (z i) t = names j) :
    N ≤ S*M := by
  have h (i : Fin N) : ∃ t : Fin S, ∃ j, atTime (z i) t.val = names j := by
    obtain ⟨t,lt,miss⟩ := miss_before tr start (bands i)
    exact ⟨⟨t,lt⟩,cover i t lt miss⟩
  let t i := Classical.choose (h i)
  let j i := Classical.choose (Classical.choose_spec (h i))
  have eq i : atTime (z i) (t i).val = names (j i) :=
    Classical.choose_spec (Classical.choose_spec (h i))
  let slot (i : Fin N) : Fin (S*M) := ⟨(t i).val + S*(j i).val, by
    have le := Nat.mul_le_mul_left S (j i).isLt
    rw [Nat.mul_succ] at le
    omega⟩
  apply BooleanMachine.fin_le slot
  intro i l e
  have same := congrArg Fin.val e
  dsimp only [slot] at same
  have ticks := congrArg (· % S) same
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (t i).isLt,
    Nat.mod_eq_of_lt (t l).isLt] at ticks
  rw [ticks] at same
  have id : j i = j l := Fin.ext (Nat.mul_left_cancel start (Nat.add_left_cancel same))
  have hit := eq i
  rw [ticks,id,← eq l] at hit
  apply distinct
  change atTime (z i) S = atTime (z l) S
  unfold atTime at *
  rw [← Nat.add_sub_of_le (Nat.le_of_lt (t l).isLt),repeat_add,repeat_add,hit]

private theorem as_iterate (x t : Nat) : atTime x t = CollatzDescent.iterate x t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have step : rule false x = CollatzDescent.step x := by
      by_cases even : x%2 = 0
      · simp [rule,CollatzDescent.step,even]
      rw [show x = 2*(x/2)+1 by omega,shortcut]
      unfold CollatzDescent.step
      split <;> omega
    unfold atTime
    rw [Nat.add_comm,repeat_add]
    change atTime (rule false x) t = _
    rw [ih,step,Nat.add_comm 1 t]
    rfl

/-- Vary only the high quotient, keeping the first S parity decisions fixed. -/
theorem residue_injective (a S : Nat) (q : Fin N → Nat) (inj : Function.Injective q) :
    Function.Injective (fun i => atTime (a + 2^S * q i) S) := by
  intro i j h
  dsimp only at h
  rw [as_iterate,as_iterate,CollatzDescent.iterate_add_pow_mul,
    CollatzDescent.iterate_add_pow_mul] at h
  exact inj (Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 3)) (Nat.add_left_cancel h))

end SmallMachineRank.HeadCount
