import SmallMachineWeightAudit

/-!
# Four-bit window scores from the scan cost checker

The checker reads low bits first and shifts old bits toward the high end
of its history register. After four bits the register contains a reversed
window. The charge up to that point depends only on the low window.
-/

namespace SmallMachineCost
open SmallMachineWeightAudit
open SmallMachineRegular (width width_pos)

private theorem width_step {x : Nat} (hx : 0 < width x) :
    width x = width (x/2) + 1 := by
  have h := width_pos.mp hx
  rw [width, if_neg (by omega)]

/-- Include the case in which the prefix exhausts the word. -/
private theorem read_prefix (r : Rule) (k s x : Nat) (hx : k ≤ width x) :
    cost r s x =
      (takeCost r k s (x % 2^k)).2 +
      cost r (takeCost r k s (x % 2^k)).1 (x / 2^k) := by
  induction k generalizing s x with
  | zero => simp [takeCost]
  | succ k ih =>
    have pos : 0 < width x := by omega
    rw [width_step pos] at hx
    rw [cost_step r s x (width_pos.mp pos), ih _ _ (Nat.succ_le_succ_iff.mp hx),
      Nat.pow_succ, takeCost, Nat.mod_mul_left_div_self, Nat.mod_mod_of_dvd _
        (Nat.dvd_mul_left 2 (2^k)), Nat.div_div_eq_div_mul, Nat.mul_comm 2 (2^k)]
    simp only [Nat.add_assoc]

private def history (i : Nat) : Nat :=
  16 + 8*(i%2) + 4*(i/2%2) + 2*(i/2/2%2) + i/2/2/2%2

private theorem four_state (r : Rule) (hm : r.size = 16) (hr : 1 ≤ r.root)
    (i : Nat) : (takeCost r 4 r.root i).1 = history i := by
  simp only [takeCost, advance, hm, history]
  repeat' split
  all_goals omega

private def price (r : Rule) (i : Nat) : Int :=
  ↑(max 1 (r.weights[history i % 16]?.getD 0))

private theorem move (r : Rule) (hm : r.size = 16) (x : Nat) :
    let s := history (first 4 x)
    let b := x/16%2
    advance r s b = history (first 4 (x/2)) ∧
    (pay r s b : Int) = price r (first 4 (x/2)) := by
  dsimp only
  have high : 32 ≤ 2 * history (first 4 x) + x/16%2 := by unfold history; omega
  have idx : (2 * history (first 4 x) + x/16%2) % 16 =
      history (first 4 (x/2)) % 16 := by
    have check : ∀ i ∈ List.range 32, (2 * history (i%16) + i/16) % 16 =
        history (i/2) % 16 := by decide +kernel
    have h := check (x%32) (List.mem_range.mpr (Nat.mod_lt x (by decide)))
    rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 32),
      Nat.mod_mul_right_div_self x 16 2, Nat.mod_mul_right_div_self x 2 16] at h
    exact h
  simp only [advance, pay, hm, if_neg (by omega : ¬ 2 * history (first 4 x) + x/16%2 < 16),
    if_neg (by omega : ¬ (16 ≤ 2 * history (first 4 x) + x/16%2 ∧
      2 * history (first 4 x) + x/16%2 < 2 * 16)), idx, Nat.add_zero, price]
  exact ⟨by unfold history; omega, trivial⟩

private theorem drop_low {x k : Nat} (hx : k < width x) : 0 < x / 2^k := by
  induction k generalizing x with
  | zero => simpa using width_pos.mp hx
  | succ k ih =>
    rw [width_step (by omega : 0 < width x)] at hx
    rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    exact ih (by omega)

private theorem shift {x : Nat} (h : 4 < width x) :
    windows 4 x = first 4 x :: windows 4 (x/2) ∧ last 4 x = last 4 (x/2) := by
  have hw := width_step (by omega : 0 < width x)
  constructor
  · unfold windows first
    rw [show width x + 1 - 4 = width (x/2) + 1 - 4 + 1 by omega,
      List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, Nat.pow_zero, Nat.div_one,
      Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm 2]
  · unfold last
    rw [show width x - 4 = width (x/2) - 4 + 1 by omega, Nat.pow_succ,
      Nat.mul_comm, ← Nat.div_div_eq_div_mul]

/-- After the first full window, the remaining cost consists of the
other full windows and the final charge. -/
private theorem suffix (r : Rule) (hm : r.size = 16) (x : Nat) (hx : 4 ≤ width x) :
    price r (first 4 x) + (cost r (history (first 4 x)) (x/16) : Int) =
      total (price r) (windows 4 x) + (finish r (history (last 4 x)) : Int) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : width x = 4
    · have bound := SmallMachineWidthAudit.fits x
      rw [h] at bound
      rw [Nat.div_eq_of_lt (show x < 16 from bound), cost, if_pos rfl]
      simp [first, last, total, windows, h, Nat.mod_eq_of_lt (show x < 16 from bound)]
    have wide : 4 < width x := by omega
    have pos := width_pos.mp (show 0 < width x by omega)
    have hw := width_step (show 0 < width x by omega)
    have tail := ih (x/2) (by omega) (by omega)
    obtain ⟨next, charge⟩ := move r hm x
    rw [cost_step _ _ _ (drop_low wide), next, Int.natCast_add, charge,
      show x/16/2 = x/2/16 by omega, tail, (shift wide).1, (shift wide).2]
    simp [total, Int.add_assoc]

/-- Any sixteen-entry history register with a positive starting state
implements a four-bit window score. This covers both a sentinel and zero
padding. The low correction replaces the first window's price by the total
of the first four payments. Short words keep their actual scan costs. -/
theorem windowScore4 (r : Rule) (hm : r.size = 16) (hr : 1 ≤ r.root) :
    WindowScore 4 (fun x => ↑(cost r r.root x)) := by
  refine ⟨price r, fun i => ↑(takeCost r 4 r.root i).2 - price r i,
    fun i => ↑(finish r (history i)), fun i => ?_, fun x hx => ?_⟩
  · unfold price
    omega
  · dsimp only
    rw [read_prefix r 4 r.root x hx, four_state r hm hr]
    have h := suffix r hm x hx
    simp only [first, show 2^4 = 16 from rfl] at h ⊢
    omega

end SmallMachineCost
