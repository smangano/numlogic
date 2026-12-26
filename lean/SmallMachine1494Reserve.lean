import SmallMachine1494Pattern

/-!
# What must a reserve for 1494 distinguish?

Suppose that a price built from width and a reserve never increases
on a tick, but grows strictly with width at any fixed reserve. A later
wider row must have a different reserve. Apply this test to the witness in
`claude/review/checks/structure-1494/qwidth-1494.log`. Lean recomputes the
moves directly from table 1494. No optimality assumption on the witness
or bound on the width of the input is needed.
-/

namespace SmallMachine1494Reserve
open SmallMachineSlow SmallMachine1494Top
open SmallMachinePump (run_add)

variable {α β : Type}

/-- A price nonincreasing on single ticks is nonincreasing on the entire orbit. -/
theorem price_run [LE β] [Std.IsPreorder β] (P : Nat → β)
    (step : ∀ x, P (tick 1494 x) ≤ P x) (x t : Nat) :
    P (run 1494 x t) ≤ P x := by
  induction t with
  | zero => exact Std.IsPreorder.le_refl _
  | succ t ih => exact Std.IsPreorder.le_trans _ _ _ (step _) ih

/-- The return need not be the least positive period. -/
theorem cycle_constant [LE β] [Std.IsPartialOrder β] (P : Nat → β)
    (step : ∀ x, P (tick 1494 x) ≤ P x)
    {x p : Nat} (hp : 0 < p) (ret : run 1494 x p = x) (i : Nat) :
    P (run 1494 x i) = P x := by
  apply Std.IsPartialOrder.le_antisymm _ _ (price_run P step x i)
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : p ≤ i
    · rw [← Nat.add_sub_of_le h, run_add, ret]
      exact ih (i-p) (by omega)
    · have e := price_run P step (run 1494 x i) (p-i)
      rw [← run_add, Nat.add_sub_of_le (by omega : i ≤ p), ret] at e
      exact e

/-- On each cycle the reserve is determined up to a single additive constant. -/
theorem reserve_on_cycle (R : Nat → Int)
    (step : ∀ x, (width (tick 1494 x) : Int) + R (tick 1494 x) ≤ (width x : Int) + R x)
    {x p : Nat} (hp : 0 < p) (ret : run 1494 x p = x) (i : Nat) :
    R (run 1494 x i) = (width x : Int) + R x - width (run 1494 x i) := by
  have e := cycle_constant (fun y => (width y : Int) + R y) step hp ret i
  omega

/-- Necessary separation property. It imposes no order on the observations. -/
def Separates (R : Nat → α) : Prop :=
  ∀ x t, R (run 1494 x t) = R x → width (run 1494 x t) ≤ width x

/-- Works also when the reserve itself is calculated from a finite observation R. -/
theorem separates_of_price [LE β] [Std.IsPreorder β] {R : Nat → α}
    (price : Nat → α → β)
    (strict : ∀ i j r, price i r ≤ price j r → i ≤ j)
    (step : ∀ x, price (width (tick 1494 x)) (R (tick 1494 x)) ≤ price (width x) (R x)) :
    Separates R := by
  intro x t same
  have bound := price_run (fun y => price (width y) (R y)) step x t
  rw [same] at bound
  exact strict _ _ _ bound

theorem separates_of_additive {R : Nat → α} (fee : α → Int)
    (step : ∀ x, (width (tick 1494 x) : Int) + fee (R (tick 1494 x)) ≤
      (width x : Int) + fee (R x)) : Separates R :=
  separates_of_price (fun w a => (w : Int) + fee a) (by intro i j r h; dsimp only at h; omega) step

def seed : Nat := 0xcc431e79725be3

/-- Check the direction numerically, avoiding repeated logarithms. -/
private def check : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, t, x =>
    let y := tick 1494 x
    (if shrink t then decide (y < x) else decide (x < y)) && check n (t+1) y

private theorem mono_width {x y : Nat} (h : x ≤ y) : width x ≤ width y :=
  width_le_iff.mpr (Nat.lt_of_le_of_lt h (width_le_iff.mp (Nat.le_refl (width y))))

private theorem check_spec {n t x : Nat} (h : check n t x = true) :
    ∀ j < n, if shrink (t+j) then
      width (run 1494 x (j+1)) + 2 = width (run 1494 x j)
    else width (run 1494 x (j+1)) = width (run 1494 x j) + 1 := by
  induction n generalizing t x with
  | zero => simp
  | succ n ih =>
    rw [check, Bool.and_eq_true] at h
    intro j lt
    cases j with
    | zero =>
      have test := h.1
      have nonzero : x ≠ 0 := by
        intro e
        simp [e, SmallMachine1494Top.zero] at test
      have d := dichotomy nonzero
      simp only [Nat.add_zero, run]
      split <;> rename_i hs
      · rw [if_pos hs, decide_eq_true_eq] at test
        have := mono_width (Nat.le_of_lt test)
        omega
      · rw [if_neg hs, decide_eq_true_eq] at test
        have := mono_width (Nat.le_of_lt test)
        omega
    | succ j =>
      have e := ih h.2 j (by omega)
      rw [show t+(j+1) = t+1+j by omega,
          show j+1+1 = 1+(j+1) by omega, run_add 1494 x 1 (j+1),
          show run 1494 x (j+1) = run 1494 (tick 1494 x) j by
            rw [Nat.add_comm, run_add]; rfl]
      exact e

private theorem check_seed : check 145 0 seed = true := by decide +kernel

theorem follows_seed : Follows seed 145 := by
  simpa only [Follows, Nat.zero_add] using check_spec check_seed

/-- One bit per tick. True represents a shrink. -/
def moves (k x : Nat) (i : Fin k) : Bool :=
  decide (width (run 1494 x (i.val+1)) < width (run 1494 x i.val))

private theorem move_eq {x t : Nat} (h : Follows x t) (j : Nat) (hj : j < t) :
    decide (width (run 1494 x (j+1)) < width (run 1494 x j)) = shrink j := by
  have e := h j hj
  split at e
  · rename_i s
    rw [s, decide_eq_true_eq]
    omega
  · rename_i s
    rw [Bool.eq_false_iff.mpr s, decide_eq_false_iff_not]
    omega

/-- One whole period gains three bits while preserving the next k decisions. -/
theorem shared_future {x k : Nat} (h : Follows x (18+k)) :
    width (run 1494 x 18) = width x + 3 ∧ moves k (run 1494 x 18) = moves k x := by
  constructor
  · have e := endpoint (h.restrict (show 18 ≤ 18+k by omega))
    rw [show lag 18 = 0 by decide +kernel, show peak 18 = 21 by decide +kernel] at e
    omega
  · funext i
    unfold moves
    rw [← run_add, ← run_add, ← Nat.add_assoc, move_eq h _ (by omega), move_eq h _ (by omega)]
    unfold shrink
    rw [show (18+i.val)%18 = i.val%18 by omega]

theorem no_move_reserve {k : Nat} (hk : k ≤ 127) (f : (Fin k → Bool) → α) :
    ¬ Separates (fun x => f (moves k x)) := by
  intro sep
  obtain ⟨gain, same⟩ := shared_future (follows_seed.restrict (show 18+k ≤ 145 by omega))
  have := sep seed 18 (congrArg f same)
  omega

/-- In particular, no signed surcharge on the next k ≤ 127 width decisions
can make bit width nonincreasing. -/
theorem no_move_additive {k : Nat} (hk : k ≤ 127) (fee : (Fin k → Bool) → Int) :
    ¬ ∀ x, (width (tick 1494 x) : Int) + fee (moves k (tick 1494 x)) ≤
      (width x : Int) + fee (moves k x) :=
  fun h => no_move_reserve hk id (separates_of_additive (R := moves k) fee h)

/-- First visits to the 25 widths from 56 through 80. -/
def recordTime (i : Fin 25) : Nat :=
  18*(i.val/3) + (if i.val%3 = 0 then 0 else if i.val%3 = 1 then 10 else 14)

private theorem record_table : ∀ i : Fin 25, recordTime i ≤ 144 ∧
    peak (recordTime i) = recordTime i + lag (recordTime i) + i.val ∧
    ∀ j : Fin 25, i < j → recordTime i < recordTime j := by decide +kernel

theorem record_width (i : Fin 25) : width (run 1494 seed (recordTime i)) = 56 + i.val := by
  obtain ⟨limit, eq, _⟩ := record_table i
  have e := endpoint (follows_seed.restrict (show recordTime i ≤ 145 by omega))
  have w : width seed = 56 := by decide +kernel
  omega

theorem distinct_25 {R : Nat → α} (sep : Separates R) :
    Function.Injective (fun i : Fin 25 => R (run 1494 seed (recordTime i))) := by
  have diff (i j : Fin 25) (lt : i < j)
      (same : R (run 1494 seed (recordTime j)) = R (run 1494 seed (recordTime i))) : False := by
    have earlier := (record_table i).2.2 j lt
    have add : recordTime i + (recordTime j - recordTime i) = recordTime j := by omega
    have e := sep (run 1494 seed (recordTime i)) (recordTime j - recordTime i)
    rw [← run_add, add, record_width, record_width] at e
    have := e same
    omega
  intro i j eq
  exact Fin.ext (by
    have a : ¬ i < j := fun h => diff i j h eq.symm
    have b : ¬ j < i := fun h => diff j i h eq
    omega)

theorem distinct_25_additive (R : Nat → Int)
    (step : ∀ x, (width (tick 1494 x) : Int) + R (tick 1494 x) ≤ (width x : Int) + R x) :
    Function.Injective (fun i : Fin 25 => R (run 1494 seed (recordTime i))) :=
  distinct_25 (separates_of_additive (R := R) id step)

/-- Maximum width seen up to and including tick h. -/
def envelope (x : Nat) : Nat → Nat
  | 0 => width x
  | h+1 => max (envelope x h) (width (run 1494 x (h+1)))

theorem envelope_le_iff (x h b : Nat) :
    envelope x h ≤ b ↔ ∀ i ≤ h, width (run 1494 x i) ≤ b := by
  induction h with
  | zero => simp [envelope, run]
  | succ h ih =>
    rw [envelope, Nat.max_le, ih]
    constructor
    · rintro ⟨prev, last⟩ i hi
      by_cases e : i = h+1
      · exact e.symm ▸ last
      exact prev i (by omega)
    · intro bound
      exact ⟨fun i hi => bound i (by omega), bound (h+1) (Nat.le_refl _)⟩

theorem envelope_lt_iff (x h b : Nat) :
    envelope x h < b ↔ ∀ i ≤ h, width (run 1494 x i) < b := by
  constructor
  · intro lt i hi
    exact Nat.lt_of_le_of_lt ((envelope_le_iff x h _).mp (Nat.le_refl _) i hi) lt
  · intro all
    have smaller : envelope x h ≤ b - 1 := by
      apply (envelope_le_iff _ _ _).mpr
      intro i hi
      have := all i hi
      omega
    have := all 0 (Nat.zero_le _)
    omega

/-- The overlapping part of two successive windows is already priced.
Only a strict new width record at the entering row can increase the price. -/
theorem envelope_rises_iff (x h : Nat) :
    envelope x h < envelope (tick 1494 x) h ↔
      ∀ i ≤ h, width (run 1494 x i) < width (run 1494 x (h+1)) := by
  have overlap := (envelope_le_iff x h _).mp (Nat.le_refl _)
  have shift (i : Nat) : run 1494 (tick 1494 x) i = run 1494 x (i+1) := by
    rw [Nat.add_comm, run_add]
    rfl
  constructor
  · intro rise
    have lt : envelope x h < width (run 1494 x (h+1)) := by
      apply Nat.lt_of_not_ge
      intro bound
      apply Nat.not_le.mpr rise
      apply (envelope_le_iff _ _ _).mpr
      intro i hi
      rw [shift]
      by_cases e : i = h
      · exact e.symm ▸ bound
      exact overlap (i+1) (by omega)
    exact (envelope_lt_iff x h _).mp lt
  · intro record
    have last := (envelope_le_iff (tick 1494 x) h _).mp (Nat.le_refl _) h (Nat.le_refl _)
    rw [shift] at last
    exact Nat.lt_of_lt_of_le ((envelope_lt_iff x h _).mpr record) last

/-- The horizon may depend on the whole current row. Success means that the
window already covers the greatest width attained anywhere in the future. -/
theorem adaptive_iff (H : Nat → Nat) :
    (∀ x, envelope (tick 1494 x) (H (tick 1494 x)) ≤ envelope x (H x)) ↔
    ∀ x t, width (run 1494 x t) ≤ envelope x (H x) := by
  constructor
  · intro step x t
    have now (y : Nat) : width y ≤ envelope y (H y) :=
      (envelope_le_iff y (H y) _).mp (Nat.le_refl _) 0 (Nat.zero_le _)
    exact Nat.le_trans (now _) (price_run (fun y => envelope y (H y)) step x t)
  · intro cover x
    apply (envelope_le_iff _ _ _).mpr
    intro i _
    have bound := cover x (1+i)
    rw [run_add] at bound
    exact bound

theorem adaptive_failure (H : Nat → Nat) {x t : Nat}
    (larger : ∀ i ≤ H x, width (run 1494 x i) < width (run 1494 x t)) :
    ¬ ∀ y, envelope (tick 1494 y) (H (tick 1494 y)) ≤ envelope y (H y) := by
  intro step
  exact Nat.not_lt.mpr ((adaptive_iff H).mp step x t)
    ((envelope_lt_iff x (H x) _).mpr larger)

/-- Tick 144 is strictly higher than every previous tick, so even an
adaptive envelope must look at least that far on this particular input. -/
theorem adaptive_seed_bound {H : Nat → Nat}
    (step : ∀ x, envelope (tick 1494 x) (H (tick 1494 x)) ≤ envelope x (H x)) :
    144 ≤ H seed := by
  apply Nat.le_of_not_gt
  intro short
  apply adaptive_failure H (x := seed) (t := 144) _ step
  intro i hi
  have e := endpoint (follows_seed.restrict (show i ≤ 145 by omega))
  have top := record_width ⟨24, by decide⟩
  rw [show recordTime ⟨24, by decide⟩ = 144 by decide +kernel] at top
  change width (run 1494 seed 144) = 80 at top
  have w : width seed = 56 := by decide +kernel
  have table : ∀ j : Fin 144, peak j.val < j.val + lag j.val + 24 := by decide +kernel
  have lower : peak i < i + lag i + 24 := table ⟨i, by omega⟩
  omega

end SmallMachine1494Reserve
