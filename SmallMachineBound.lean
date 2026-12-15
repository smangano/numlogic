import SmallMachineSlow

/-!
# Turning a bounded numerical observable into eventual repetition

A certificate may choose its own bound for each seed. It is enough to show
a nonincrease outside a fixed band and a bounded change inside the band.
-/

namespace SmallMachineBound
open SmallMachineSlow

def Cycles (c : Nat) : Prop :=
  Flushes c ∧ ∀ x, ∃ i j, i < j ∧ run c x i = run c x j

theorem repeat_of_bounded {c x : Nat} (h : ∃ b, ∀ n, run c x n ≤ b) :
    ∃ i j, i < j ∧ run c x i = run c x j := by
  obtain ⟨b,hb⟩ := h
  apply Classical.byContradiction
  intro no
  have nr : NoRepeat c x := fun i j lt eq => no ⟨i,j,lt,eq⟩
  obtain ⟨i,hi⟩ := nr.escapes b
  exact Nat.not_lt.mpr (hb i) (hi i (Nat.le_refl _))

theorem finite_max (f : Nat → Nat) (n : Nat) :
    ∃ b, ∀ i < n, f i ≤ b := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨max b (f n),fun i hi => ?_⟩
    by_cases e : i = n
    · subst i; omega
    · have := hb i (by omega); omega

end SmallMachineBound
