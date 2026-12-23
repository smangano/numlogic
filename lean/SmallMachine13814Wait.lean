import SmallMachine13814Pruning
import SmallMachine13814Exit

/-! # A uniform bound for a single wait above any permanent block -/

namespace SmallMachine13814.Sync
open SmallMachineRegular (width)

/-- Avoiding an extension for k transitions requires rank greater
than k, up to the 20 layers eliminated by successor pruning. -/
private theorem future (p : Pair) (k : Nat) (hk : k ≤ 20)
    (h : ∀ t ≤ k, ¬ Extension (steps p t)) : k < grade p := by
  induction k generalizing p with
  | zero =>
    exact Nat.pos_of_ne_zero (fun z => h 0 (by omega) ((label_step p).1 z))
  | succ k ih =>
    have after := ih (step p) (by omega) (fun t ht => by
      have e := h (1+t) (by omega)
      rw [steps_add] at e
      exact e)
    have nz : grade p ≠ 0 := fun z => h 0 (by omega) ((label_step p).1 z)
    by_cases lo : grade p ≤ 20
    · have := (label_step p).2.1 (by omega) lo
      omega
    · omega

/-- At each tick in the surviving region, the rank grows until it
reaches the ending windows. The orbit itself supplies each predecessor. -/
private theorem past (p : Pair) (k : Nat)
    (h : ∀ t ≤ k, 20 < grade (steps p t)) :
    min 33 (21+k) ≤ grade (steps p k) := by
  induction k with
  | zero =>
    have := h 0 (by omega)
    omega
  | succ k ih =>
    have prev := ih (fun t ht => h t (by omega))
    have later := (label_step (steps p k)).2.2.1 (h k (by omega)) (h (k+1) (by omega))
    rw [steps]
    omega

/-- When V and W are absent through n+32 inclusive, every window
from time 12 through n+12 inclusive must agree with an ending. -/
theorem middle_windows (p : Pair) (n : Nat)
    (avoid : ∀ t ≤ n+32, ¬ Extension (steps p t)) :
    ∀ t ≤ n, Ending (win (steps (steps p 12) t)) := by
  intro t ht
  rw [← steps_add]
  apply (label_step _).2.2.2
  have h := past p (12+t) (fun k hk =>
    future (steps p k) 20 (by omega) (fun j hj => by
      rw [← steps_add]
      exact avoid _ (by omega)))
  omega

/-- A useful stronger dichotomy. Without an extension in the entire
interval the actual remainder at tick 12 is already an exact ending. -/
theorem ending_at_twelve (p : Pair)
    (avoid : ∀ t ≤ width p.2 + 32, ¬ Extension (steps p t)) :
    Ending (steps p 12) :=
  force_ending _ _ (size_twelve p) (middle_windows p _ avoid)

/-- From an arbitrary phase and remainder, there is an extension or
an exact ending by n+32. The width n is measured at this cut. -/
theorem later_wait (p : Pair) : ∃ t ≤ width p.2 + 32, Event (steps p t) := by
  by_cases h : ∃ t ≤ width p.2 + 32, Extension (steps p t)
  · obtain ⟨t,ht,ext⟩ := h
    exact ⟨t,ht,.inr ext⟩
  · exact ⟨12,by omega,.inl (ending_at_twelve p (fun t ht e => h ⟨t,ht,e⟩))⟩

/-- The bound holds for the first event, counting time zero. There
are no skipped events even when several removals coincide. -/
theorem first_event (p : Pair) :
    ∃ t ≤ width p.2 + 32, Event (steps p t) ∧ ∀ s < t, ¬ Event (steps p s) := by
  obtain ⟨k,hk,e⟩ := later_wait p
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ s < k, Event (steps p s)
    · obtain ⟨s,hs,ev⟩ := h
      exact ih s hs (by omega) ev
    · exact ⟨k,hk,e,fun s hs hit => h ⟨s,hs,hit⟩⟩

end SmallMachine13814.Sync
