import SmallMachineWidthAudit
import SmallMachineWeightAudit
import SmallMachineParents
import SmallMachinePermutation

/-! # Tests on the actual tick, after dropping its first output bit

All statements are about the 24 entries of SmallMachineFamilies.targets.
The reduction from 39 transfers escape, which need not transfer the
existence of a certificate of any particular kind.
-/

namespace SmallMachineMethodAudit
open SmallMachineSlow SmallMachinePump SmallMachineFamilies
open SmallMachinePermutation SmallMachineParents SmallMachineGray

variable {c : Nat}

set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- An arbitrary input-dependent mask of consecutive low ones, including
the empty mask. This allows more choices than the 29132 formula. -/
def GrayMask (c : Nat) : Prop := ∀ x, ∃ d, tick c x = G x ^^^ M d

theorem mask_obstruction (hc : c ∈ targets) : ¬GrayMask c := by
  have check : ∀ a ∈ targets, ∃ x : Fin 8,
      let r := G x.val ^^^ tick a x.val
      r < 31 ∧ ∀ d : Fin 5, r ≠ M d.val := by decide +kernel
  obtain ⟨x,small,ne⟩ := check c hc
  intro h
  obtain ⟨d,eq⟩ := h x.val
  rw [eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at small ne
  by_cases lt : d < 5
  · exact ne ⟨d,lt⟩ rfl
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ d by omega)
  unfold M at small
  omega

/-- The column proof of cycling and the prefix proof of escape both
require each row to emit independently of the current input. -/
theorem row_obstruction (hc : c ∈ targets) :
    (∀ V, ¬SmallMachineColumn.Good c V) ∧
    (∀ B C, ¬SmallMachinePrefix.Rule c B C) := by
  have check : ∀ a ∈ targets, ¬(∀ (q : State) (b : Bit), out a q b = out a q 0) := by
    decide +kernel
  exact ⟨fun _ h => check c hc h.2.1, fun _ _ h => check c hc h.2.1⟩

/-- The other 21 maps already have a collision among positive inputs
through 13. The three permutations have no omitted value. -/
theorem injection_iff (hc : c ∈ targets) : Function.Injective (tick c) ↔ Triple c := by
  have check : ∀ a ∈ targets, (a = 11286 ∨ a = 23643 ∨ a = 28724) ∨
      ∃ x y : Fin 14, 0 < x.val ∧ x.val < y.val ∧ tick a x.val = tick a y.val := by
    decide +kernel
  refine ⟨fun hi => ?_, fun h => (bijection h).1⟩
  rcases check c hc with h|⟨x,y,_,lt,eq⟩
  · exact h
  · exact (Nat.ne_of_lt lt (hi eq)).elim

theorem no_missing_value (hc : c ∈ targets) :
    ¬(Function.Injective (tick c) ∧ ¬Function.Surjective (tick c)) :=
  fun h => h.2 (bijection ((injection_iff hc).mp h.1)).2

def retainedCodes : List Nat := [1494,14031,1611,11286,20358,23643,28724]

/-- This test classifies information in the low-wire readings, independent
of whether the tick itself is one-to-one. -/
theorem parity_split (hc : c ∈ targets) :
    (c ∈ retainedCodes →
      ∀ k x y, (∀ t < k, low (run c x t) = low (run c y t)) → x % 2^k = y % 2^k) ∧
    (c ∉ retainedCodes →
      ∃ x y, 0 < x ∧ x < y ∧ ∀ t, low (run c x t) = low (run c y t)) := by
  have check : ∀ a ∈ targets, a ∈ SmallMachineFactors.original ∧
      (a ∈ retainedCodes ↔ permutationRows a) := by decide +kernel
  obtain ⟨mem,h⟩ := check c hc
  exact ⟨fun a => retained mem (h.mp a), fun a => lost mem (mt h.mpr a)⟩

private theorem iter (onto : Function.Surjective (tick c)) (t : Nat) :
    Function.Surjective (fun x => run c x t) := by
  induction t with
  | zero => exact fun y => ⟨y,rfl⟩
  | succ t ih =>
    intro y
    obtain ⟨z,hz⟩ := onto y
    obtain ⟨x,hx⟩ := ih z
    exact ⟨x,(congrArg (tick c) hx).trans hz⟩

/-- Reuse the counting lemma in SmallMachinePermutation, including for the
two-to-one copy-flip maps. The input and the comparison value can both
be required to exceed any given lower bound. -/
theorem onto_obstruction (onto : Function.Surjective (tick c)) (j k N : Nat) :
    ∃ x, N ≤ x ∧ N ≤ run c x j ∧ run c x (j+k) ≤ run c x j := by
  obtain ⟨b,hb⟩ := SmallMachineBound.finite_max (fun x => run c x j) N
  obtain ⟨y,large,le⟩ := surjective_nonincrease (iter onto k) (max N (b+1))
  obtain ⟨x,hx⟩ := iter onto j y
  change run c x j = y at hx
  refine ⟨x,?_,?_,?_⟩
  · by_cases h : x < N
    · have := hb x h
      omega
    · omega
  · omega
  · rw [run_add,hx]
    exact le

theorem five_onto (hc : c ∈ [1494,14031,11286,23643,28724]) :
    Function.Surjective (tick c) := by
  have h : CopyFlip c ∨ Triple c := by
    simp at hc
    unfold CopyFlip Triple
    omega
  rcases h with h|h
  · exact fun y => ⟨parent c 0 y, parent_tick h 0 y⟩
  · exact (bijection h).2

open SmallMachineWidthAudit SmallMachineRegular

/-- If all comparison values are reachable, no delay improves either
the width test or the window-score test. Apply with five_onto. -/
theorem any_delay (hc : c ∈ targets) (onto : Function.Surjective (tick c))
    (j k : Nat) (hk : 1 ≤ k) (hi : k ≤ 4) :
    (∀ b ≤ 6, ¬ W c j k b) ∧
    ∀ h, 1 ≤ h → h ≤ 4 → ∀ p, SmallMachineWeightAudit.WindowScore h p →
      ¬ SmallMachineWeightAudit.Drops c j k p := by
  constructor
  · intro b hb w
    apply outside hc
    refine ⟨0,k,b,by decide,hk,hi,hb,fun y => ?_⟩
    obtain ⟨x,hx⟩ := iter onto j y
    change run c x j = y at hx
    have a := w x
    rw [run_add,hx] at a
    simpa [run] using a
  · intro h lo up p price drop
    apply SmallMachineWeightAudit.excluded (j := 0) hc (by decide) hk hi lo up price
    intro y large
    obtain ⟨x,hx⟩ := iter onto j y
    change run c x j = y at hx
    have a := drop x
    rw [run_add,hx] at a
    simpa [run] using a large

private theorem below (x n : Nat) : 2^n ≤ x ↔ n < width x := by
  induction n generalizing x with
  | zero => rw [width_pos,Nat.pow_zero]; omega
  | succ n ih =>
    by_cases z : x = 0
    · subst x
      have := Nat.pow_pos (by decide : 0 < 2) (n := n+1)
      rw [width, if_pos rfl]
      omega
    rw [width,if_neg z,Nat.pow_succ]
    have := ih (x/2)
    omega

/-- These two machines never lose width. A longer comparison gap
cannot repair the failure of gap one. -/
theorem any_gap (hc : c = 1611 ∨ c = 20358) {j k b : Nat}
    (hj : j ≤ 3) (hk : 1 ≤ k) (hb : b ≤ 6) : ¬ W c j k b := by
  have mem : c ∈ targets := by rcases hc with rfl|rfl <;> decide +kernel
  intro w
  apply outside mem
  refine ⟨j,1,b,hj,by decide,by decide,hb,fun x => ?_⟩
  have mono (t : Nat) : width (run c x t) ≤ width (run c x (t+1)) := by
    let n := width (run c x (t+1))
    apply Classical.byContradiction
    intro h
    have big := (below _ n).mpr (Nat.lt_of_not_ge h)
    have next := SmallMachineRemainder.width_floor c (by omega) _ _ big
    exact Nat.lt_irrefl n ((below _ n).mp next)
  have h : ∀ i, width (run c x (j+1)) ≤ width (run c x (j+1+i)) := by
    intro i
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => exact Nat.le_trans ih (mono _)
  have a := h (k-1)
  rw [show j+1+(k-1) = j+k by omega] at a
  exact Nat.le_trans a (w x)

end SmallMachineMethodAudit
