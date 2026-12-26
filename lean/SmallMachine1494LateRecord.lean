import SmallMachine1494FixedClock

/-!
# Counterexamples to the 212-tick peak price on 1494

Time zero denotes the input. A strict width record at time n+1 forces a
one-step increase for every fixed horizon h ≤ n, starting at time n-h.
The calculations below use the integer recurrence, independently of the
Python search and of the generation of the earlier witness file.
-/

namespace SmallMachine1494LateRecord
open SmallMachineSlow SmallMachine1494Top SmallMachine1494Reserve
open SmallMachine1494FixedClock
open SmallMachinePump (run_add)

def Record (x n : Nat) : Prop :=
  envelope x n < width (run 1494 x (n+1))

theorem Record.rise {x n h : Nat} (rec : Record x n) (short : h ≤ n) :
    let y := run 1494 x (n-h)
    envelope y h < envelope (tick 1494 y) h := by
  apply (envelope_rises_iff _ _).mpr
  intro i hi
  rw [← run_add, ← run_add, show n-h+(h+1) = n+1 by omega]
  exact (envelope_lt_iff _ _ _).mp rec _ (by omega)

theorem Record.required {x n : Nat} (rec : Record x n) {H : Nat → Nat}
    (works : Works H) : n+1 ≤ H x := by
  apply Nat.le_of_not_gt
  intro short
  apply adaptive_failure H (x := x) (t := n+1) _ works
  intro i hi
  exact (envelope_lt_iff _ _ _).mp rec i (by omega)

/-- The first hit of the seeded 48-bit search. -/
def sample := 235619509546840

set_option maxHeartbeats 6000000 in
theorem sample_trace :
    width sample = 48 ∧ width (run 1494 sample 2) = 50 ∧
    envelope sample 254 = 50 ∧ width (run 1494 sample 255) = 51 ∧
    run 1494 sample 42 = 31591510548382 := by decide +kernel

theorem sample_record : Record sample 254 := by
  unfold Record
  rw [sample_trace.2.2.1, sample_trace.2.2.2.1]
  decide

set_option maxHeartbeats 6000000 in
/-- A one-tick violation at a concrete integer, even without the preceding path. -/
theorem direct :
    tick 1494 31591510548382 = 63997498312005 ∧
    envelope 31591510548382 212 = 50 ∧
    envelope 63997498312005 212 = 51 := by decide +kernel

theorem refute_212 : ¬ Works (fun _ => 212) := by
  intro works
  have := sample_record.required works
  change 255 ≤ 212 at this
  omega

set_option maxHeartbeats 6000000 in
theorem sample_cycles :
    run 1494 sample 462 = 58 ∧ tick 1494 58 = 11 ∧
    tick 1494 11 = 28 ∧ tick 1494 28 = 58 := by decide +kernel

/-- Line 556 of qrows-two-periods.txt. The original log measured an
initial move pattern, not the time to the widest future row. -/
def archived := 2103004728495380458

set_option maxHeartbeats 10000000 in
theorem archived_trace :
    width archived = 61 ∧ width (run 1494 archived 212) = 72 ∧
    envelope archived 383 = 72 ∧ width (run 1494 archived 384) = 73 := by
  decide +kernel

theorem archived_record : Record archived 383 := by
  unfold Record
  rw [archived_trace.2.2.1, archived_trace.2.2.2]
  decide

theorem fixed_bound {b : Nat} (h : Works (fun _ => b)) : 384 ≤ b :=
  archived_record.required h

/-- Each earlier phase must look at least as far as the new record. -/
theorem remaining {H : Nat → Nat} (h : Works H) (t : Nat) (ht : t ≤ 383) :
    384 - t ≤ H (run 1494 archived t) := by
  have r : Record (run 1494 archived t) (383-t) := by
    apply (envelope_lt_iff _ _ _).mpr
    intro i hi
    rw [← run_add, ← run_add, show t+(383-t+1) = 383+1 by omega]
    exact (envelope_lt_iff _ _ _).mp archived_record _ (by omega)
  have := r.required h
  omega

set_option maxHeartbeats 15000000 in
theorem archived_cycles :
    run 1494 archived 641 = 58 ∧ envelope archived 643 = 73 := by decide +kernel

/-- A return and the maximum through the last distinct phase suffice for all time. -/
private theorem after_return {x i j : Nat} (lt : i < j)
    (ret : run 1494 x i = run 1494 x j) (t : Nat) :
    width (run 1494 x t) ≤ envelope x (j-1) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < j
    · exact (envelope_le_iff _ _ _).mp (Nat.le_refl _) t (by omega)
    have earlier := ih (i + (t-j)) (by omega)
    rwa [run_add, ret, ← run_add, Nat.add_sub_of_le (by omega : j ≤ t)] at earlier

/-- The width attained at 384 is the actual all-time maximum of this orbit. -/
theorem archived_peak (t : Nat) : width (run 1494 archived t) ≤ 73 := by
  have ret : run 1494 archived 641 = run 1494 archived (641+3) := by
    rw [run_add, archived_cycles.1]
    decide +kernel
  have bound := after_return (by decide) ret t
  rw [show 641+3-1 = 643 by decide, archived_cycles.2] at bound
  exact bound

end SmallMachine1494LateRecord
