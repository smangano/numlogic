import SmallMachine1494LateRecord
import SmallMachineCopyRaw

/-!
# Records before the low padding runs out on 1494

Starting with n low zeros gives the raw scanner n ticks. At tick t ≤ n
there are n-t padding bits left, so the quantity to compare is raw width
minus elapsed time. Escape of the raw scanner alone gives no such estimate.
-/

namespace SmallMachine1494RawRecord
open SmallMachineSlow SmallMachine1494Top SmallMachine1494LateRecord
open SmallMachineCopyRaw (A orbit orbit_pos hf)
open SmallMachine1494FixedClock (Works)

private theorem scale (x d : Nat) : A (2^d * x) = 2^d * A x := by
  induction d with
  | zero => simp
  | succ d ih =>
    unfold A at *
    rw [Nat.pow_succ', Nat.mul_assoc, Nat.mul_assoc, scan_step hf,
      show low (2 * (2^d * x)) = 0 by apply Fin.ext; simp [low],
      Nat.mul_div_cancel_left _ (by decide : 0 < 2), show next 1494 0 0 = 0 by rfl,
      show out 1494 0 0 = 0 by rfl, Nat.zero_add, ih]

/-- Extends SmallMachine1494LateColumns.padded to every intermediate tick. -/
theorem padded_run (x : Nat) {t n : Nat} (ht : t ≤ n) :
    run 1494 (2^n * x) t = 2^(n-t) * orbit x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, ih (by omega), tick, ← A, scale, show n-t = n-(t+1)+1 by omega,
      Nat.pow_succ', Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rfl

theorem padded_width {x t n : Nat} (hx : 0 < x) (ht : t ≤ n) :
    width (run 1494 (2^n * x) t) = n-t + width (orbit x t) := by
  rw [padded_run x ht]
  generalize n-t = d
  induction d with
  | zero => simp
  | succ d ih =>
    have pos := Nat.mul_pos (Nat.two_pow_pos d) (orbit_pos hx t)
    rw [Nat.pow_succ', Nat.mul_assoc, width_step (by omega),
      Nat.mul_div_cancel_left _ (by decide : 0 < 2), ih]
    omega

/-- A strict record at tick n+1 for width(A^t x) - t.
Cross addition avoids truncated subtraction. -/
def RawRecord (x n : Nat) : Prop :=
  ∀ i ≤ n, width (orbit x i) + (n+1) < width (orbit x (n+1)) + i

theorem padded_record_iff {x n : Nat} (hx : 0 < x) :
    Record (2^(n+1) * x) n ↔ RawRecord x n := by
  rw [Record, SmallMachine1494Reserve.envelope_lt_iff, padded_width hx (Nat.le_refl _)]
  unfold RawRecord
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [padded_width hx (by omega : i ≤ n+1)]
  omega

/-- The seed may vary with the requested horizon. -/
theorem no_fixed_of_raw
    (late : ∀ b, ∃ x n, 0 < x ∧ b ≤ n ∧ RawRecord x n)
    (h : Nat) : ¬ Works (fun _ => h) := by
  intro works
  obtain ⟨x, n, hx, hn, rec⟩ := late h
  have : n+1 ≤ h := ((padded_record_iff hx).mpr rec).required works
  omega

end SmallMachine1494RawRecord
