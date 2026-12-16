import SmallMachineRankPowerWait
import SmallMachineRankHighWait
import SmallMachineRankBand

/-!
# Either binary alignment requires a power of the input width

Use the arithmetic shortcut Collatz definition directly in the final statement.
The high-aligned conclusion is stronger and holds in every sufficiently long
band of consecutive widths.
-/
namespace SmallMachineRank
open SmallMachineRegular SmallMachineFiveArithmetic

theorem arithmetic_step : rule false = CollatzDescent.step := by
  funext x
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · rw [rule,CollatzDescent.step,if_pos h,if_pos h]
  rw [CollatzDescent.step,if_neg (by omega),show x = 2*(x/2)+1 by omega,shortcut]
  omega

/-- Every high-aligned presentation admits failures longer than N ticks
within the next 2^q+5q widths, starting at any N ≥ width B. -/
theorem linear_wait_high {q : ℕ} {R : Rel}
    (reg : ∃ D : SmallMachineU.EnvelopeLower.DFA Bool q, Cut.Realizes true D R)
    (tr : Trans R) (wf : WellFounded (Edge R)) (B N : ℕ) (start : width B ≤ N) :
    ∃ z r : ℕ, N ≤ width z ∧ N < r ∧ width z < N+2^q+5*q ∧
      (∀ i, i ≤ r → B < Nat.repeat CollatzDescent.step i z) ∧
      (∀ d, 0 < d → d ≤ r → ¬R z (Nat.repeat CollatzDescent.step d z)) := by
  obtain ⟨D,h⟩ := reg
  rw [← arithmetic_step]
  exact High.linear_wait High.collatz_growth D h tr wf B N start

/-- At arbitrarily large widths n, no iterate in the first r ticks
ranks below the seed, where r ≥ n^(1/(q*(2^q−1)+2)). The integer form
keeps the endpoint exact. The entire segment avoids the cutoff. -/
theorem power_wait {q : ℕ} {R : Rel} (reg : Presented q R) (tr : Trans R)
    (wf : WellFounded (Edge R)) (B N : ℕ) :
    ∃ z r : ℕ, N ≤ width z ∧ 0 < r ∧ width z ≤ r^(q*(2^q-1)+2) ∧
      (∀ i, i ≤ r → B < Nat.repeat CollatzDescent.step i z) ∧
      (∀ d, 0 < d → d ≤ r → ¬R z (Nat.repeat CollatzDescent.step d z)) := by
  obtain ⟨high,D,h⟩ := reg
  cases high with
  | false =>
    rw [← arithmetic_step]
    exact Low.power_wait D h tr wf B N
  | true =>
    let M := N + width B + 2^q + 5*q + 2
    have size : M = N + width B + 2^q + 5*q + 2 := rfl
    have two := Nat.two_pow_pos q
    obtain ⟨z,r,big,hr,cap,miss⟩ := linear_wait_high ⟨D,h⟩ tr wf B M (by omega)
    refine ⟨z,r,by omega,by omega,?_,miss⟩
    calc
      _ ≤ r*2 := by omega
      _ ≤ r^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

end SmallMachineRank
