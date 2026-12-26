import SmallMachine1494Psi
import SmallMachine1494Top
import SmallMachineCopyRaw

/-!
# Long columns of 1494 after any fixed delay

Vary the input through the powers of two. After reading the input and
then any fixed number of high zero cells, the normalized column length
tends to infinity. This says nothing about escape for any one input.
-/

namespace SmallMachine1494LateColumns
open SmallMachineSlow SmallMachineGrowth SmallMachine1494Top
open SmallMachine1494Psi (strip orbit row_orbit row_column stack_strip stack_lt)
open SmallMachinePump (run_add)

/-- The first n ticks remove the n low zeros while applying the raw scanner
to the remaining bits. -/
theorem padded (x n : Nat) :
    run 1494 (2^n * x) n = SmallMachineCopyRaw.orbit x n := by
  have blank (m : Nat) : feed 1494 (List.replicate m 0) 0 = (List.replicate m 0, 0) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ, feed, show out 1494 0 (low 0) = 0 by rfl, ih]
      rfl
  have zeros : start 1494 0 n = List.replicate n 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [start, ih, Nat.zero_div, Nat.zero_mod, blank, List.replicate_succ']
      simp only [show next 1494 0 (low 0) = 0 by decide +kernel]
  have eq := start_eq SmallMachineCopyRaw.hf 0 x n
  rw [Nat.zero_add, Nat.zero_div, Nat.zero_add, zeros] at eq
  rw [eq]
  clear zeros eq
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', stack_append, ih]
    rfl

def column (n k : Nat) : List State :=
  orbit (strip (start 1494 (2^n) (n+1) ++ [0])) k

theorem column_row (n k : Nat) :
    SmallMachine1494Psi.row (column n k) = run 1494 (SmallMachineCopyRaw.orbit 1 n) (2+k) := by
  have hx : 2^n < 2^(n+1) := by
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos n
    omega
  have eq := padded 1 n
  rw [Nat.mul_one] at eq
  have same (w : List State) : SmallMachine1494Psi.row (strip w) =
      SmallMachine1494Psi.row w := by rw [SmallMachine1494Psi.row, stack_strip]; rfl
  rw [column, row_orbit, same, row_column hx, ← run_add, ← eq, ← run_add,
    show n + 1 + 1 + k = n + (2 + k) by omega]

private theorem width_loss (x t : Nat) :
    width x ≤ width (run 1494 x t) + 2*t := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [run]
    by_cases h : run 1494 x t = 0
    · rw [h, width_zero] at ih
      omega
    have := dichotomy h
    omega

/-- No fixed number of further zero cells gives a uniform length bound. -/
theorem long_columns (k b : Nat) :
    ∃ n₀, ∀ n ≥ n₀, b < (column n k).length := by
  obtain ⟨n₀,h⟩ := SmallMachineCopyRaw.escapes (x := 1) (by decide) (2^(2*b + 2*(2+k)))
  refine ⟨n₀, fun n hn => Nat.lt_of_not_ge fun short => ?_⟩
  have size : width (SmallMachine1494Psi.row (column n k)) ≤ 2*b := by
    apply width_le_iff.mpr
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_lt_of_le
      (stack_lt (column n k) 0 0 (by decide)) (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [column_row] at size
  have := width_loss (SmallMachineCopyRaw.orbit 1 n) (2+k)
  exact Nat.not_lt.mpr (Nat.le_of_lt (h n hn)) (width_le_iff.mp (by omega))

/-- Even if the empty column gets a separate value, a constant price on
nonempty columns cannot cover their lengths at this delay. -/
theorem no_constant_bound (k : Nat) :
    ¬ ∃ b, ∀ n, column n k ≠ [] → (column n k).length ≤ b := by
  rintro ⟨b,h⟩
  obtain ⟨n,hn⟩ := long_columns k b
  have big := hn n (Nat.le_refl _)
  exact Nat.not_le.mpr big (h n (by intro he; simp [he] at big))

end SmallMachine1494LateColumns
