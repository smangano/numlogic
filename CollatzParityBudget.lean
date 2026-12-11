import CollatzUniversalReturn
import CollatzSparseMachine
import CollatzReturnDensity

/-!
# A finite residue rule with no external predicate

Follow the ordinary shortcut if a prefix in the next w parities has
odd density at most 7/13. Otherwise round the odd output down to even.
The first successful prefix also works from each point of its interior.
This gives an unconditional descent and convergence bound for every w ≥ 2.
Pointwise agreement for some (and then every larger) w is exactly Collatz.
-/

namespace CollatzParityBudget

open CollatzDescent CollatzRunDescent CollatzSparseMachine

def passes (w n : Nat) : Bool :=
  (List.range w).any fun i => decide (13 * oddCount n (i+1) ≤ 7*(i+1))

theorem passes_iff (w n : Nat) :
    passes w n ↔ ∃ j, 0 < j ∧ j ≤ w ∧ 13 * oddCount n j ≤ 7*j := by
  simp only [passes, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, ok⟩
    exact ⟨i+1, by omega, by omega, ok⟩
  · rintro ⟨_|i, pos, hi, ok⟩
    · omega
    · exact ⟨i, by omega, ok⟩

theorem passes_mono {v w n : Nat} (le : v ≤ w) (ok : passes v n) : passes w n := by
  obtain ⟨j, pos, early, low⟩ := (passes_iff v n).mp ok
  exact (passes_iff w n).mpr ⟨j, pos, Nat.le_trans early le, low⟩

def machine (w n : Nat) : Nat :=
  if passes w n then step n else step n - 1

theorem even_passes (w n : Nat) (hw : 2 ≤ w) (ev : n%2 = 0) : passes w n :=
  (passes_iff w n).mpr ⟨1, by omega, by omega, by simp [oddCount, ev]⟩

theorem one_passes (w n : Nat) (hw : 2 ≤ w) (one : n%4 = 1) : passes w n := by
  have odd : n%2 ≠ 0 := by omega
  have ev : step n%2 = 0 := by rw [step, if_neg odd]; omega
  exact (passes_iff w n).mpr ⟨2, by omega, hw, by simp [oddCount, odd, ev]⟩

theorem fails_three (w n : Nat) (hw : 2 ≤ w) (fail : ¬passes w n) : n%4 = 3 := by
  have a : n%2 ≠ 0 := fun h => fail (even_passes w n hw h)
  have b : n%4 ≠ 1 := fun h => fail (one_passes w n hw h)
  omega

theorem even (w n : Nat) (hw : 2 ≤ w) (ev : n%2 = 0) :
    machine w n = n/2 := by simp [machine, even_passes w n hw ev, step, ev]

theorem odd (w n : Nat) (hw : 2 ≤ w) (hn : n%2 = 1) :
    n < machine w n ∧ (machine w n = (3*n+1)/2 ∨ machine w n = (3*n-1)/2) := by
  by_cases ok : passes w n
  · rw [machine, if_pos ok, step, if_neg (by omega)]
    omega
  have := fails_three w n hw ok
  rw [machine, if_neg ok, step, if_neg (by omega)]
  omega

theorem agrees_iff (w n : Nat) (hw : 2 ≤ w) :
    machine w n = step n ↔ passes w n := by
  unfold machine
  split
  · simp_all
  · rename_i fail
    have := fails_three w n hw fail
    rw [step, if_neg (by omega)]
    exact ⟨fun bad => False.elim (by omega), fun h => (fail h).elim⟩

/-- The edited sets decrease with the size of the window. -/
theorem persists (v w n : Nat) (hv : 2 ≤ v) (le : v ≤ w)
    (eq : machine v n = step n) : machine w n = step n :=
  (agrees_iff w n (by omega)).mpr (passes_mono le ((agrees_iff v n hv).mp eq))

/-- A new odd step never outputs a multiple of 3. -/
theorem leaves_three (w n : Nat) (hw : 2 ≤ w) (hn : n%2 = 1) :
    machine w n % 3 ≠ 0 := by
  rcases (odd w n hw hn).2 with a|a <;> omega

theorem positive (w n : Nat) (hw : 2 ≤ w) (pos : 0 < n) :
    0 < machine w n := by
  by_cases ev : n%2 = 0
  · rw [even _ _ hw ev]; omega
  exact Nat.lt_trans pos (odd w n hw (by omega)).1

/-- Until the first drop, each prefix already consumed has nonnegative
surplus. The remaining suffix therefore still certifies the original end. -/
theorem certified_descent (w n j : Nat) (hw : 2 ≤ w) (hn : 3 ≤ n)
    (pos : 0 < j) (early : j ≤ w) (low : 13*oddCount n j ≤ 7*j) :
    ∃ i ≤ j, run (machine w) n i < n := by
  by_cases hit : ∃ i ≤ j, run (machine w) n i < n
  · exact hit
  have stays (t : Nat) (ht : t ≤ j) : n ≤ run (machine w) n t :=
    Nat.le_of_not_gt (fun h => hit ⟨t, ht, h⟩)
  have same (i : Nat) (hi : i ≤ j) : run (machine w) n i = iterate n i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      cases i with
      | zero => rfl
      | succ k =>
        have high (t : Nat) (ht : t ≤ k) : n ≤ iterate n t := by
          rw [← ih t (by omega) (by omega)]
          exact stays _ (by omega)
        have above : 7*k ≤ 13*oddCount n k := by
          by_cases hz : k = 0
          · omega
          have := CollatzCutObstruction.odd_surplus_prefix n k hn high (by omega)
          omega
        have split := oddCount_add_steps n k (j-k)
        rw [Nat.add_sub_of_le (by omega : k ≤ j)] at split
        have suffix : passes w (iterate n k) :=
          (passes_iff _ _).mpr ⟨j-k, by omega, by omega, by omega⟩
        rw [run_add, ih k (by omega) (by omega), iterate_add_steps]
        exact (agrees_iff w _ hw).mpr suffix
  have high (t : Nat) (ht : t ≤ j) : n ≤ iterate n t := by
    rw [← same _ ht]
    exact stays _ ht
  have := CollatzCutObstruction.odd_surplus_prefix n j hn high pos
  omega

theorem descends (w n : Nat) (hw : 2 ≤ w) (hn : 1 < n) :
    ∃ t ≤ w, run (machine w) n t < n := by
  by_cases ev : n%2 = 0
  · refine ⟨1, by omega, ?_⟩
    change machine w n < n
    rw [even _ _ hw ev]
    omega
  by_cases ok : passes w n
  · obtain ⟨j, pos, early, low⟩ := (passes_iff _ _).mp ok
    obtain ⟨i, hi, drop⟩ := certified_descent w n j hw (by omega) pos early low
    exact ⟨i, by omega, drop⟩
  · have := fails_three w n hw ok
    have eq : machine w n = (3*n+1)/2 - 1 := by
      rw [machine, if_neg ok, step, if_neg ev]
    refine ⟨2, hw, ?_⟩
    change machine w (machine w n) < n
    rw [even _ _ hw (by omega)]
    omega

theorem time_bound (w n : Nat) (hw : 2 ≤ w) (pos : 0 < n) :
    ∃ t ≤ (n-1)*w, run (machine w) n t = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases one : n = 1
    · exact ⟨0, Nat.zero_le _, one⟩
    obtain ⟨j, early, drop⟩ := descends w n hw (by omega)
    have high (x t : Nat) (hx : 0 < x) : 0 < run (machine w) x t := by
      induction t generalizing x with
      | zero => exact hx
      | succ t h => exact h _ (positive _ _ hw hx)
    obtain ⟨t, time, done⟩ := ih _ drop (high n j pos)
    refine ⟨j+t, ?_, by rw [run_add, done]⟩
    have := Nat.mul_le_mul_right w
      (show run (machine w) n j - 1 + 1 ≤ n-1 by have := high n j pos; omega)
    rw [Nat.succ_mul] at this
    omega

theorem total (w : Nat) (hw : 2 ≤ w) : Total (machine w) := by
  intro n hn
  obtain ⟨t, _, hit⟩ := time_bound w n hw hn
  exact ⟨t, hit⟩

theorem passes_lift (w n q : Nat) : passes w (n+2^w*q) = passes w n := by
  have same (j : Nat) (le : j ≤ w) : oddCount (n+2^w*q) j = oddCount n j := by
    rw [show 2^w*q = 2^j*(2^(w-j)*q) by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le le], oddCount_add_pow_mul]
  apply Bool.eq_iff_iff.mpr
  rw [passes_iff, passes_iff]
  constructor <;> rintro ⟨j, pos, le, h⟩ <;> refine ⟨j, pos, le, ?_⟩
  · rwa [same j le] at h
  · rwa [same j le]

theorem row (w n q : Nat) (hw : 2 ≤ w) :
    machine w (n+2^w*q) = machine w n + stepScale n * 2^(w-1) * q := by
  have shift : 2^w*q = 2*(2^(w-1)*q) := by
    rw [← Nat.mul_assoc, ← Nat.pow_succ', show (w-1).succ = w by omega]
  unfold machine
  rw [passes_lift, shift, step_add_two_mul, Nat.mul_assoc (stepScale n)]
  split
  · rfl
  · rename_i fail
    have := fails_three w n hw fail
    have : 0 < step n := by rw [step, if_neg (by omega)]; omega
    omega

theorem table (w : Nat) (hw : 2 ≤ w) : Table (machine w) (2^w) :=
  ⟨Nat.two_pow_pos _, fun n _ => ⟨_, _, fun q => row w n q hw⟩⟩

/-- Agreement at each fixed integer eventually becomes permanent
precisely when the ordinary shortcut converges for every positive input. -/
theorem stabilization_iff :
    (∀ n : Nat, ∃ v, ∀ w ≥ v, machine w n = step n) ↔
      (∀ n : Nat, 0 < n → ∃ t, iterate n t = 1) := by
  rw [← CollatzUniversalReturn.unrestricted_return_iff_collatz]
  constructor
  · intro stable n _
    obtain ⟨v, h⟩ := stable n
    obtain ⟨j, pos, _, cert⟩ := (passes_iff _ _).mp
      ((agrees_iff (v+2) n (by omega)).mp (h _ (by omega)))
    exact ⟨j, pos, cert⟩
  · intro ret n
    by_cases small : n ≤ 1
    · refine ⟨2, fun w hw => (agrees_iff w n hw).mpr ?_⟩
      by_cases ev : n%2 = 0
      · exact even_passes w n hw ev
      · exact one_passes w n hw (by omega)
    obtain ⟨j, pos, low⟩ := ret n (by omega)
    exact ⟨j+2, fun w hw => (agrees_iff w n (by omega)).mpr
      ((passes_iff w n).mpr ⟨j, pos, by omega, low⟩)⟩

theorem always_an_edit (w : Nat) (hw : 2 ≤ w) :
    machine w (2^w-1) ≠ step (2^w-1) := by
  rw [Ne, agrees_iff _ _ hw, passes_iff]
  rintro ⟨j, pos, early, low⟩
  have := (CollatzUniversalReturn.width_obstruction w hw).2 j pos early
  omega

/-- A single finite set of low residues covers all changes, even if
the digit string above the decision window is arbitrarily long. -/
def exceptional (m : Nat) :=
  (List.range (2^(13*m))).filter (fun a => decide (7*m < oddCount a (13*m)))

theorem changed (m n : Nat) (hm : 0 < m) (ne : machine (13*m) n ≠ step n) :
    n % 2^(13*m) ∈ exceptional m := by
  let w := 13*m
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)), ?_⟩
  apply decide_eq_true
  apply Nat.lt_of_not_ge
  intro few
  have good : passes w (n % 2^w) := (passes_iff _ _).mpr
    ⟨w, by unfold w; omega, Nat.le_refl _, by unfold w; omega⟩
  have lift := passes_lift w (n % 2^w) (n / 2^w)
  rw [Nat.mod_add_div] at lift
  exact ne ((agrees_iff w n (by unfold w; omega)).mpr (lift.trans good))

theorem sparse_tables (K : Nat) :
    ∃ m, 0 < m ∧ K * (exceptional m).length < 2^(13*m) ∧
      Table (machine (13*m)) (2^(13*m)) ∧ Total (machine (13*m)) ∧
      ∀ n, machine (13*m) n ≠ step n → n % 2^(13*m) ∈ exceptional m := by
  obtain ⟨m, pos, few⟩ := CollatzReturnDensity.rare K
  exact ⟨m, pos, few, table _ (by omega), total _ (by omega), fun n => changed m n pos⟩

end CollatzParityBudget
