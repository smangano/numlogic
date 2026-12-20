import SmallMachine17169

/-!
# Machine 17169: from eleven comparisons to the two cycles

Every block of 22 ticks starting at tick two either lowers the score
or starts at one of seven values. The only transient among them, 108,
enters the five-cycle in one tick.
-/

namespace SmallMachine17169
open SmallMachineSlow SmallMachinePump

theorem cycle_edges :
    tick 17169 0 = 0 ∧ [15,30,27,60,54].map (tick 17169) = [30,27,60,54,15] := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- Ten equalities do not yet force the seven-value conclusion. -/
theorem ten_can_fail :
    run 17169 4176 2 = 15468 ∧
    (∀ i ∈ List.range 11, score (run 17169 4176 (2 + 2*i)) = 40) ∧
    score (run 17169 4176 24) = 20 := by
  decide +kernel

private theorem block_nonincrease (x n : Nat) :
    score (run 17169 x (2 + 2*n)) ≤ score (run 17169 x 2) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact Nat.le_trans (nonincrease x _ (by omega)) ih

private theorem after_one {y : Nat} (hy : y ∈ [0,15,27,30,54,60,108]) (n : Nat) :
    run 17169 y (n+1) ∈ [0,15,27,30,54,60] := by
  have step : ∀ z ∈ [0,15,27,30,54,60,108], tick 17169 z ∈ [0,15,27,30,54,60] := by
    decide +kernel
  induction n with
  | zero => exact step y hy
  | succ n ih => exact step _ (List.mem_append_left [108] ih)

private theorem returns : ∀ y ∈ [0,15,27,30,54,60], run 17169 y 5 = y := by
  decide +kernel

variable (plateau : ∀ x : Nat, score (run 17169 x 24) = score (run 17169 x 2) →
  run 17169 x 2 ∈ [0,15,27,30,54,60,108])
include plateau

/-- The initial score bounds the number of strict drops before cycle entry. -/
theorem reaches_of_plateau (x t : Nat) (ht : 22 * score (run 17169 x 2) + 3 ≤ t) :
    run 17169 x t ∈ [0,15,27,30,54,60] := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    rcases Nat.eq_or_lt_of_le (block_nonincrease x 11) with eq | drop
    · rw [show t = 2 + (t-3+1) by omega, run_add]
      exact after_one (plateau x eq) _
    · change score (run 17169 x (22+2)) < score (run 17169 x 2) at drop
      rw [run_add] at drop
      rw [show t = 22 + (t-22) by omega, run_add]
      exact ih (t-22) (by omega) _ (by omega)

theorem periodic_iff_of_plateau (x : Nat) :
    (∃ p, 0 < p ∧ run 17169 x p = x) ↔ x ∈ [0,15,27,30,54,60] := by
  constructor
  · rintro ⟨p,hp,ret⟩
    have repeat_at (n : Nat) : run 17169 x (n*p) = x := by
      induction n with
      | zero => rw [Nat.zero_mul, run]
      | succ n ih => rw [Nat.succ_mul, run_add, ih, ret]
    have mem := reaches_of_plateau plateau x _ (Nat.le_mul_of_pos_right _ hp)
    rw [repeat_at] at mem
    exact mem
  · exact fun hx => ⟨5, by decide, returns x hx⟩

theorem fixed_iff_of_plateau (x : Nat) : tick 17169 x = x ↔ x = 0 := by
  constructor
  · intro h
    have check : ∀ y ∈ [0,15,27,30,54,60], tick 17169 y = y → y = 0 := by decide +kernel
    exact check x ((periodic_iff_of_plateau plateau x).mp ⟨1, by decide, h⟩) h
  · rintro rfl
    exact cycle_edges.1

theorem period_five_iff_of_plateau (x : Nat) :
    (run 17169 x 5 = x ∧ ∀ k, 0 < k → k < 5 → run 17169 x k ≠ x) ↔
      x ∈ [15,27,30,54,60] := by
  constructor
  · rintro ⟨ret,least⟩
    have mem := (periodic_iff_of_plateau plateau x).mp ⟨5, by decide, ret⟩
    exact (List.mem_cons.mp mem).resolve_left fun h =>
      least 1 (by decide) (by decide) ((fixed_iff_of_plateau plateau x).mpr h)
  · intro hx
    have check : ∀ y ∈ [15,27,30,54,60],
        ∀ k ∈ List.range 5, 0 < k → run 17169 y k ≠ y := by decide +kernel
    exact ⟨returns x (List.mem_cons_of_mem 0 hx),
      fun k hk h => check x hx k (List.mem_range.mpr h) hk⟩

end SmallMachine17169
