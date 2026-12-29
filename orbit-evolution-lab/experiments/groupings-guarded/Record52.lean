import Proof000

/-!
# The exact starting inputs for record 52

The frozen 120-state directed reader (expanded experiment, cap 128)
allows SGGGSSGS only from group 7. Its input automaton can reach that
group only along a finite set of paths. A decreasing counter bounds
their length. The final four-bit test and the two real traces are
checked directly in the kernel.
-/

namespace Guarded1494
open SmallMachineRegular (width)
open SmallMachineSlow (low)
open OELCoverage (last)
open OELGrouping (trace)
open Test1494 (graph reader label vertex tracks)

def record52 : List Int := [-2,1,1,1,-2,-2,1,-2]

theorem starts52 : graph.starts record52 = [7] := by decide +kernel

private theorem needs7 (x t : Nat) (h : trace 1494 x t = record52) :
    vertex x = 7 := by
  have h' := tracks.path x t
  rw [h, starts52] at h'
  exact List.mem_singleton.mp h'

/-- Positive exactly on states that can still reach the accepting state 14.
The counter includes that final state. -/
private def remaining (u : Fin 120) : Nat :=
  match u.val with
  | 0 => 5
  | 1 | 2 => 4
  | 3 | 6 => 3
  | 8 => 2
  | 14 => 1
  | _ => 0

private theorem accepts : ∀ u, label u = 7 → 0 < remaining u := by decide +kernel

private theorem decreases : ∀ u b, 0 < remaining (reader.step u b) →
    remaining (reader.step u b) < remaining u := by decide +kernel

private theorem short (x : Nat) (u : Fin 120) (h : label (last reader u x) = 7) :
    width x < remaining u := by
  induction x using Nat.strongRecOn generalizing u with
  | ind x ih =>
    rw [width]
    rw [last] at h
    by_cases hx : x = 0
    · rw [if_pos hx] at h ⊢
      exact accepts u h
    · rw [if_neg hx] at h ⊢
      have h' := ih (x / 2) (by omega) (reader.step u (low x)) h
      exact Nat.lt_of_le_of_lt h' (decreases _ _ (by omega))

theorem exclude52 (x t : Nat) (hx : 5 ≤ width x) : trace 1494 x t ≠ record52 := by
  intro h
  exact Nat.not_lt.mpr hx (short x reader.root (needs7 x t h))

private theorem narrow {x : Nat} (hx : width x < 5) : x < 16 := by
  apply Nat.lt_of_not_ge
  intro h
  rw [width, if_neg (by omega), width, if_neg (by omega), width, if_neg (by omega),
    width, if_neg (by omega), width, if_neg (by omega)] at hx
  omega

theorem record52_iff (x : Nat) : trace 1494 x 8 = record52 ↔ x = 12 ∨ x = 15 := by
  constructor
  · intro h
    have h7 := needs7 x 8 h
    have hx : width x < 5 := short x reader.root h7
    have test : ∀ i : Fin 16, vertex i.val = 7 → i.val = 12 ∨ i.val = 15 := by
      decide +kernel
    exact test ⟨x, narrow hx⟩ h7
  · rintro (rfl | rfl) <;> decide +kernel

/-- Five is the least possible inclusive starting width. -/
theorem sharp52 (W : Nat) :
    (∀ x t, W ≤ width x → trace 1494 x t ≠ record52) ↔ 5 ≤ W := by
  constructor
  · intro h
    have h4 : width 12 = 4 := by decide +kernel
    have : ¬ W ≤ width 12 := fun hw =>
      h 12 8 hw ((record52_iff 12).mpr (.inl rfl))
    omega
  · exact fun h x t hx => exclude52 x t (Nat.le_trans h hx)

/-- Audit records 7, 21, 22 and 24 in that order. -/
def fourWords : List (List Int) := [
  [-2,1,1,1,-2,1,-2], [-2,1,1,1,-2,-2,1,1,1],
  [-2,1,1,-2,1,-2], [-2,1,1,-2,-2,1,1,1]]

theorem excludesFour (w : List Int) (hw : w ∈ fourWords) (x t : Nat) :
    trace 1494 x t ≠ w := by
  have check : ∀ word ∈ fourWords, graph.starts word = [] := by decide +kernel
  exact tracks.excludes (check w hw) x t

theorem noGGGG (x t : Nat) : trace 1494 x t ≠ [1,1,1,1] :=
  tracks.excludes (by decide +kernel) x t

#print axioms record52_iff
#print axioms sharp52
#print axioms excludesFour
#print axioms noGGGG
end Guarded1494
