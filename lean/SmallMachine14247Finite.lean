import SmallMachine14247Images

/-! # Exact finite cutoff for the 14247 experiment

Every width is checked at its own deadline. The lower bound is attained
by a fifteen-bit input, so this also gives the least additive constant
on the checked interval. The upper bound has a width hypothesis.
-/

namespace SmallMachine14247
open SmallMachineSlow
open SmallMachineRegular (width)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked : ∀ n : Fin 25, Tree.check n.val = true := by
  decide +kernel

theorem deadline24 (x : Nat) (hx : width x ≤ 24) :
    OnCycle (run 14247 x (2 * width x + 3)) :=
  Tree.check_sound (checked ⟨width x, by omega⟩) (Nat.le_refl _)

theorem deadline22 (x : Nat) (hx : width x ≤ 22) :
    OnCycle (run 14247 x (2 * width x + 3)) :=
  deadline24 x (by omega)

theorem optimal22 (c : Nat) :
    (∀ x, width x ≤ 22 → OnCycle (run 14247 x (2 * width x + c))) ↔ 3 ≤ c := by
  constructor
  · intro h
    have le : width 22616 ≤ 22 := by rw [witness22616.1]; decide
    have hit := h 22616 le
    have miss : ¬ OnCycle (run 14247 22616 32) := by rw [witness22616.2.1]; decide
    apply Classical.byContradiction
    intro low
    exact miss (onCycle_mono hit (by rw [witness22616.1]; omega))
  · intro h x hx
    exact onCycle_mono (deadline22 x hx) (by omega)

theorem optimal24 (c : Nat) :
    (∀ x, width x ≤ 24 → OnCycle (run 14247 x (2 * width x + c))) ↔ 3 ≤ c := by
  constructor
  · intro h
    exact (optimal22 c).mp (fun x hx => h x (by omega))
  · intro h x hx
    exact onCycle_mono (deadline24 x hx) (by omega)

end SmallMachine14247
