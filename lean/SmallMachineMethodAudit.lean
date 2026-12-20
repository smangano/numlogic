import SmallMachineFamilies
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

/-- A delay does not help if all intermediate values can be reached.
Reuse the counting lemma in SmallMachinePermutation, including for the
two-to-one copy-flip maps. The input and the comparison value can both
be required to exceed any given lower bound. -/
theorem onto_obstruction (onto : Function.Surjective (tick c)) (j k N : Nat) :
    ∃ x, N ≤ x ∧ N ≤ run c x j ∧ run c x (j+k) ≤ run c x j := by
  have iter (t : Nat) : Function.Surjective (fun x => run c x t) := by
    induction t with
    | zero => exact fun y => ⟨y,rfl⟩
    | succ t ih =>
      intro y
      obtain ⟨z,hz⟩ := onto y
      obtain ⟨x,hx⟩ := ih z
      exact ⟨x,(congrArg (tick c) hx).trans hz⟩
  obtain ⟨b,hb⟩ := SmallMachineBound.finite_max (fun x => run c x j) N
  obtain ⟨y,large,le⟩ := surjective_nonincrease (iter k) (max N (b+1))
  obtain ⟨x,hx⟩ := iter j y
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

end SmallMachineMethodAudit
