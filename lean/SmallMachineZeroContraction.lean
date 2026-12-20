import SmallMachine321Runs

/-!
# Strict zero-run contraction on 25902 and 28350

Claude's 20:29 UTC argument of 20 December 2026, using the row check
from the 20:33 reply. An output zero needs two adjacent input zeros.
We reason about finite scans, including the flush, so zeros above the
highest one cannot be mistaken for part of a run.
-/

namespace SmallMachineZeroRuns
open SmallMachineSlow SmallMachine321

/-- Only state zero reading zero can emit zero, and an input one
cannot enter state zero. The flush contains no counted zeros. -/
private def Rows (c : Nat) : Prop :=
  Flushes c ∧
  (∀ q b, out c q b = 0 → q = 0 ∧ b.val = 0) ∧
  (∀ q b, next c q b = 0 → b.val = 0) ∧
  ∀ q, trailing (flush c q) = 0 ∧ longest (flush c q / 2) = 0

private theorem rows {c : Nat} (hc : c = 25902 ∨ c = 28350) : Rows c := by
  rcases hc with rfl|rfl <;> unfold Rows <;> decide +kernel

/-- The low bit of the scan and the rest of the output, even on padding. -/
private theorem split_scan {c : Nat} (h : Rows c) (q : State) (x : Nat) :
    (scan c q x % 2 = 0 → q = 0 ∧ x%2 = 0) ∧
    scan c q x / 2 = scan c (next c q (low x)) (x/2) := by
  rw [scan_step h.1]
  have bit : out c q (low x) < 2 := Nat.mod_lt _ (by decide)
  exact ⟨fun he => h.2.1 q (low x) (by omega), by omega⟩

/-- Before discarding the first emission a low zero run cannot grow. -/
private theorem trailing_scan {c : Nat} (h : Rows c) (q : State) (x : Nat) :
    trailing (scan c q x) ≤ trailing x := by
  induction x using Nat.strongRecOn generalizing q with
  | ind x ih =>
    by_cases hz : x = 0
    · subst x
      rw [scan_zero, (h.2.2.2 q).1]
      exact Nat.zero_le _
    obtain ⟨bit,rest⟩ := split_scan h q x
    rw [trailing.eq_1 (scan c q x)]
    split
    · exact Nat.zero_le _
    split
    · rename_i he
      rw [rest, trailing.eq_1 x, if_neg hz, if_pos (bit he).2]
      exact Nat.succ_le_succ (ih _ (by omega) _)
    · exact Nat.zero_le _

/-- Once the first emission is discarded a low run of length r > 0
requires the first r+1 input bits to be zero. -/
private theorem low_run {c : Nat} (h : Rows c) (q : State) (x : Nat) (hx : x ≠ 0) :
    trailing (scan c q x / 2) ≤ longest x - 1 := by
  rw [(split_scan h q x).2]
  let s := next c q (low x)
  by_cases he : scan c s (x/2) % 2 = 0
  · have hs := ((split_scan h s (x/2)).1 he).1
    have hn : x%2 = 0 := h.2.2.1 q (low x) hs
    have le := trailing_le x
    rw [trailing.eq_1 x, if_neg hx, if_pos hn] at le
    exact Nat.le_trans (trailing_scan h s (x/2)) (by omega)
  · change trailing (scan c s (x/2)) ≤ _
    rw [trailing, if_neg (by omega), if_neg he]
    exact Nat.zero_le _

/-- For runs higher up, apply the same argument from the next state. -/
private theorem scan_bound {c : Nat} (h : Rows c) (q : State) (x : Nat) :
    longest (scan c q x / 2) ≤ longest x - 1 := by
  induction x using Nat.strongRecOn generalizing q with
  | ind x ih =>
    by_cases hz : x = 0
    · subst x
      rw [scan_zero, (h.2.2.2 q).2]
      exact Nat.zero_le _
    rw [longest.eq_1 (scan c q x / 2)]
    split
    · exact Nat.zero_le _
    apply Nat.max_le.mpr
    refine ⟨low_run h q x hz, ?_⟩
    rw [(split_scan h q x).2]
    apply Nat.le_trans (ih (x/2) (by omega) _)
    rw [longest.eq_1 x, if_neg hz]
    omega

theorem contraction {c : Nat} (hc : c = 25902 ∨ c = 28350) (x : Nat) :
    longest (tick c x) ≤ longest x - 1 :=
  scan_bound (rows hc) 0 x

/-- A one in the input survives in the full scan. For the one-bit
input the flush still supplies a one after dropping the low wire. -/
theorem positive {c : Nat} (hc : c = 25902 ∨ c = 28350) (x : Nat) (hx : 0 < x) :
    0 < tick c x := by
  have h := rows hc
  have pos (q : State) (n : Nat) (hn : 0 < n) : 0 < scan c q n := by
    induction n using Nat.strongRecOn generalizing q with
    | ind n ih =>
      obtain ⟨lo,hi⟩ := split_scan h q n
      by_cases hz : scan c q n = 0
      · have := (lo (by omega)).2
        have := ih (n/2) (by omega) (next c q (low n)) (by omega)
        omega
      · omega
  by_cases one : x = 1
  · subst x; rcases hc with rfl|rfl <;> decide +kernel
  rw [tick_step h.1]
  exact pos _ _ (by omega)

theorem runs_bound {c : Nat} (hc : c = 25902 ∨ c = 28350) (x t : Nat) :
    longest (run c x t) ≤ longest x - t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [run]
    have := contraction hc (run c x t)
    omega

end SmallMachineZeroRuns
