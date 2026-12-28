import M15Removal
import SmallMachine13814Frame

/-!
# Verifying a finite price table against the 13814 removal goal

The existing entry and closure lemmas place each fixed orbit in a system
of 120 parity-compatible rows. The supplied price depends only on a row.
Adding it to the full signed height must give a nonincreasing quantity.
This argument needs no period, no equality of distant iterates and no
common bound on the time required to enter the reduced system.
-/

namespace M15

open SmallMachine13814.Sync SmallMachineSlow

/-- Indices are the climb bit, phase, height residue and gap. -/
abbrev Price := Bit → Phase → Fin 10 → Bit → Nat

/-- Reduce the height only in the table lookup. In particular, a fall
from residue zero has height -1 in the comparison and residue 9 in the
lookup. Actual orbit gaps are either zero or one on the relevant tail. -/
def value (price : Price) (d : Bit) (s : Frame) : Int :=
  s.2.1 + ↑(price d s.1 ⟨(s.2.1 % 10).toNat, by omega⟩ (Fin.ofNat 2 s.2.2))

/-- The certificate checks one signed difference inequality for each
admissible row. No row is dropped on the basis of observed reachability. -/
abbrev Good (price : Price) : Prop :=
  ∀ d : Bit, ∀ i : Phase, ∀ r : Fin 10, ∀ g : Bit,
    (i.val + r.val) % 2 = 1 →
      value price d (move d (i, ↑r.val, g.val)) ≤ value price d (i, ↑r.val, g.val)

private theorem shift_value (price : Price) (d : Bit) (k : Int) (s : Frame) :
    value price d (shiftHeight k s) = value price d s + 10*k := by
  simp only [value, shiftHeight, show (s.2.1 + 10*k)%10 = s.2.1%10 by omega]
  omega

/-- Lift from the ten representatives to every nonnegative height. -/
private theorem lift {price : Price} (ok : Good price) (d : Bit)
    (i : Phase) (b g : Nat) (f : (i.val+b)%2 = 1) (sm : g ≤ 1) :
    value price d (move d (i,↑b,g)) ≤ value price d (i,↑b,g) := by
  have edge : value price d (move d (i,↑(b%10),g)) ≤ value price d (i,↑(b%10),g) :=
    ok d i ⟨b%10, by omega⟩ ⟨g, by omega⟩ (by dsimp; omega)
  have base : shiftHeight (↑(b/10)) (i,↑(b%10),g) = (i,↑b,g) := by
    simp only [shiftHeight, Prod.mk.injEq, true_and, and_true]
    omega
  rw [← base, shift_move, shift_value, shift_value]
  omega

private theorem bound_tail {price : Price} (ok : Good price)
    {p : Pair} {d : Bit} (q : Quiet p d) (sm : barrierGap p ≤ 1) (t : Nat) :
    height (steps p t) ≤ (value price d (frame p)).toNat := by
  have bound : value price d (frame (steps p t)) ≤ value price d (frame p) := by
    induction t with
    | zero => exact Int.le_refl _
    | succ t ih =>
      have small := stays_small q sm t
      rw [steps, frame_step (q.shift t) small]
      exact Int.le_trans (lift ok d _ _ _ (height_spec _).1 small) ih
  have floor : (height (steps p t) : Int) ≤ value price d (frame (steps p t)) := by
    simp only [value, frame]
    omega
  omega

theorem price_bound (price : Price) (ok : Good price) (p : Pair) :
    ∃ M, ∀ t, height (steps p t) ≤ M := by
  obtain ⟨k,d,q⟩ := quiet_tail p
  obtain ⟨j,sm⟩ := small_tail q
  obtain ⟨M,before⟩ := bounded_prefix p (k+j)
  refine ⟨max M (value price d (frame (steps (steps p k) j))).toNat, ?_⟩
  intro t
  by_cases early : t < k+j
  · exact Nat.le_trans (before _ early) (Nat.le_max_left _ _)
  · apply Nat.le_trans _ (Nat.le_max_right _ _)
    have h := bound_tail ok (q.shift j) sm (t-(k+j))
    rw [← steps_add, ← steps_add, show k+(j+(t-(k+j))) = t by omega] at h
    exact h

/-- A price table, together with its finite check, suffices to exclude
infinite removal chains from arbitrary finite remainders. -/
theorem verify (price : Price) (h : Good price) : NoInfiniteRemovals :=
  certify defect height defect_step
    (by intro p; rw [defect_v]; omega)
    (fun p => Nat.le_of_eq (defect_w p).symm)
    (lower_step .w)
    (by intro p; have := height_W p; omega)
    (price_bound price h)

end M15
