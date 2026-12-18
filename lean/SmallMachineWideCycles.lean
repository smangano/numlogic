import SmallMachineSlow

/-!
# Wide cycles in three machines with apparently growing orbits

Each orbit here has exact period 16 and has the indicated width at
every step. The witnesses show why a proof of escape must account for
large exceptional inputs when testing a uniform growth bound.

To reconstruct the seeds, start with the low-wire time series encoded
by bit t of 0x3ded, 0x8bb and 0x84b respectively, for t from 0 to 15.
Compute the next state at each time. In that state exactly one input
bit emits the current wire's bit at time (t+1) mod 16. This gives the
time series at the next wire. The checks below use only forward ticks.
-/

namespace SmallMachineWideCycles
open SmallMachineSlow

/-- A fixed number of scan steps followed by the two zero-wire outputs.
The structural recursion makes the wide examples cheap to check. -/
private def bounded (c : Nat) : Nat → State → Nat → Nat
  | 0, q, _ => flush c q
  | n+1, q, x => out c q (low x) + 2 * bounded c n (next c q (low x)) (x/2)

private theorem bounded_eq {c : Nat} (hf : Flushes c) (n : Nat) (q : State)
    (x : Nat) (h : x < 2^n) : bounded c n q x = scan c q x := by
  induction n generalizing q x with
  | zero =>
    rw [Nat.pow_zero] at h
    rw [show x = 0 by omega, bounded, scan_zero]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rw [bounded, scan_step hf, ih _ _ (by omega)]

private def check (c w x : Nat) : Nat → Nat → Bool
  | 0, y => y == x
  | n+1, y =>
    decide (2^w ≤ 2*y ∧ y < 2^w) && (y != x) &&
      check c w x n (bounded c w 0 y / 2)

private theorem sound {c w x : Nat} (hf : Flushes c) (n t : Nat)
    (h : check c w x n (run c x t) = true) :
    run c x (t+n) = x ∧ ∀ i, t ≤ i → i < t+n →
      run c x i ≠ x ∧ 2^w ≤ 2*run c x i ∧ run c x i < 2^w := by
  induction n generalizing t with
  | zero => simp [check] at h; exact ⟨h, by omega⟩
  | succ n ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    obtain ⟨⟨hw, ne⟩, tail⟩ := h
    rw [bounded_eq hf _ _ _ hw.2] at tail
    obtain ⟨finish, prev⟩ := ih (t+1) tail
    rw [show t + (n+1) = t+1+n by omega]
    refine ⟨finish, fun i lo hi => ?_⟩
    by_cases he : i = t
    · subst i; exact ⟨ne, hw⟩
    · exact prev i (by omega) hi

/-- The base word has width w, returns in 16 steps, and all fifteen
intermediate words have width w and differ from the base word. -/
def Cycle16 (c w x : Nat) : Prop :=
  Flushes c ∧ 2^w ≤ 2*x ∧ x < 2^w ∧ run c x 16 = x ∧
    ∀ i, 0 < i → i < 16 → run c x i ≠ x ∧ 2^w ≤ 2*run c x i ∧ run c x i < 2^w

private theorem verify {c w x : Nat} (hf : Flushes c) (hw : 2^w ≤ 2*x ∧ x < 2^w)
    (h : check c w x 15 (bounded c w 0 x / 2) = true) : Cycle16 c w x := by
  rw [bounded_eq hf _ _ _ hw.2] at h
  obtain ⟨finish, prev⟩ := sound (w := w) (x := x) hf 15 1 h
  exact ⟨hf, hw.1, hw.2, finish, prev⟩

def seed1611 :=
  0x901fd267d34343ec88f47682d6cc925799a9d9cc27f97c1dda4622f492ae35b91ab4da5deff7ed526b
def seed20358 :=
  0x480fee60f6e1d24461b9b0bd55137001d486262ff491f7ff3eef230691c8adf1b0de5a6f7423acd2b5d
def seed28707 :=
  0x1bfd4c774c304fa6de12f45f8c911c6ca219cdd10755b4fcd2707794e3568325c163126d2954a8b3865

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem cycle_1611 : Cycle16 1611 328 seed1611 :=
  verify (by decide) (by decide +kernel) (by decide +kernel)

theorem cycle_20358 : Cycle16 20358 331 seed20358 :=
  verify (by decide) (by decide +kernel) (by decide +kernel)

theorem cycle_28707 : Cycle16 28707 329 seed28707 :=
  verify (by decide) (by decide +kernel) (by decide +kernel)

end SmallMachineWideCycles
