import CollatzDigitEnvelope
import CollatzMersenneObstacle

/-!
# A count of the outputs of the width machine

The sum of the parity weights is multiplied by five with each added
input bit. A sharp endpoint bound handles the low odd counts.
Together these give a cover for the outputs at widths divisible by five.

On a nonrepeating positive orbit, the reciprocal contribution from
the shell with lower edge `32^(m-1)` and upper edge `32^m` is at most
`(27^m+29^m)/32^(m-1)`. Summing the two geometric series bounds the
cumulative odd-step correction in the real growth formula. Thus a
divergent orbit must have `3^s/2^t` tend to infinity, where `s` counts
odd steps through time `t`. The formal results here are the finite
output and orbit-visit bounds used in that argument.
-/

namespace CollatzWidthGrowth

open CollatzDescent CollatzRunDescent CollatzDigitEnvelope

def parityWeight (w a : Nat) : Nat :=
  3^oddCount a w * 2^(w-oddCount a w)

private theorem weight_append_even (w a : Nat) (even : iterate a w % 2 = 0) :
    parityWeight (w+1) a = 2*parityWeight w a := by
  have count : oddCount a (w+1) = oddCount a w := by
    rw [oddCount_add_steps]
    simp [oddCount, even]
  unfold parityWeight
  rw [count, show w+1-oddCount a w = (w-oddCount a w)+1 by
    have bound := oddCount_le a w
    omega, Nat.pow_succ]
  ac_rfl

private theorem weight_append_odd (w a : Nat) (odd : iterate a w % 2 ≠ 0) :
    parityWeight (w+1) a = 3*parityWeight w a := by
  have count : oddCount a (w+1) = oddCount a w+1 := by
    rw [oddCount_add_steps]
    simp [oddCount, odd]
  unfold parityWeight
  rw [count, Nat.add_sub_add_right, Nat.pow_succ]
  ac_rfl

theorem parity_weight_split (w a : Nat) :
    parityWeight (w+1) a + parityWeight (w+1) (a+2^w) = 5*parityWeight w a := by
  have count : oddCount (a+2^w) w = oddCount a w := by
    simpa using oddCount_add_pow_mul a 1 w
  have equalWeight : parityWeight w (a+2^w) = parityWeight w a := by
    simp only [parityWeight, count]
  have flip := prefix_next_parity_flips a w
  by_cases even : iterate a w % 2 = 0
  · rw [weight_append_even w a even, weight_append_odd w _ (by omega), equalWeight]
    omega
  · rw [weight_append_odd w a even, weight_append_even w _ (by omega), equalWeight]
    omega

private theorem sum_pair_weights (xs : List Nat) (w : Nat) :
    (xs.map (parityWeight (w+1))).sum +
        (xs.map (fun a => parityWeight (w+1) (a+2^w))).sum =
      5*(xs.map (parityWeight w)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.mul_add]
    calc
      _ = (parityWeight (w+1) a + parityWeight (w+1) (a+2^w)) +
          ((xs.map (parityWeight (w+1))).sum +
            (xs.map (fun a => parityWeight (w+1) (a+2^w))).sum) := by ac_rfl
      _ = _ := by rw [parity_weight_split, ih]

/-- All parity weights sum to exactly five to the input width. -/
theorem parity_weight_sum (w : Nat) :
    ((List.range (2^w)).map (parityWeight w)).sum = 5^w := by
  induction w with
  | zero => decide
  | succ w ih =>
    rw [show 2^(w+1) = 2^w+2^w by rw [Nat.pow_succ, Nat.mul_two],
      List.range_add, List.map_append, List.sum_append, List.map_map]
    simp only [Nat.add_comm (2^w)]
    change ((List.range (2^w)).map (parityWeight (w+1))).sum +
      ((List.range (2^w)).map (fun a => parityWeight (w+1) (a+2^w))).sum = _
    rw [sum_pair_weights, ih, Nat.pow_succ, Nat.mul_comm]

private theorem heavy_weight (m a : Nat) (many : 3*m ≤ oddCount a (5*m)) :
    108^m ≤ parityWeight (5*m) a := by
  let s := oddCount a (5*m)
  let d := s-3*m
  have limit : s ≤ 5*m := oddCount_le a (5*m)
  have oddSplit : 3*m+d = s := Nat.add_sub_of_le many
  have evenSplit : (5*m-s)+d = 2*m := by dsimp [d]; omega
  change 108^m ≤ 3^s*2^(5*m-s)
  calc
    108^m = 3^(3*m)*2^(2*m) := by
      rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    _ = (3^(3*m)*2^d)*2^(5*m-s) := by rw [← evenSplit, Nat.pow_add]; ac_rfl
    _ ≤ (3^(3*m)*3^d)*2^(5*m-s) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d))
    _ = _ := by rw [← Nat.pow_add, oddSplit]

private theorem filter_weight_bound (xs : List Nat) (f : Nat → Nat) (keep : Nat → Bool)
    (cutoff : Nat) (each : ∀ a ∈ xs, keep a → cutoff ≤ f a) :
    cutoff*(xs.filter keep).length ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have tail := ih (fun b hb => each b (List.mem_cons_of_mem _ hb))
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases selected : keep a
    · simp only [selected, if_true, List.length_cons, Nat.mul_add, Nat.mul_one]
      have head := each a (by simp) selected
      omega
    · simp only [selected, Bool.false_eq_true, if_false]
      omega

/-- The high-odd-count inputs to the `5*m`-bit machine fit in a list
of length at most `29^m`. -/
theorem high_odd_count_bound (m : Nat) :
    ((List.range (2^(5*m))).filter (fun a => decide (3*m < oddCount a (5*m)))).length ≤ 29^m := by
  let high := ((List.range (2^(5*m))).filter (fun a => decide (3*m < oddCount a (5*m)))).length
  have hweight : 108^m*high ≤ 3125^m := by
    calc
      _ ≤ ((List.range (2^(5*m))).map (parityWeight (5*m))).sum :=
        filter_weight_bound _ _ _ _ (by
          intro a _ chosen
          exact heavy_weight m a (Nat.le_of_lt (of_decide_eq_true chosen)))
      _ = _ := by rw [parity_weight_sum, Nat.pow_mul]
  have mass : 3125^m ≤ 108^m*29^m := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) m
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans hweight mass) (Nat.pow_pos (by decide))

/-- The whole `5*m`-bit machine, run for `5*m` clocks, has at most
`27^m+29^m` distinct outputs. The cover may contain repetitions. -/
theorem five_bit_output_cover (m : Nat) :
    ∃ cover : List Nat, cover.length ≤ 27^m+29^m ∧
      ∀ a < 2^(5*m), iterate a (5*m) ∈ cover := by
  let rare := (List.range (2^(5*m))).filter (fun a => decide (3*m < oddCount a (5*m)))
  refine ⟨List.range (27^m) ++ rare.map (iterate · (5*m)), ?_, ?_⟩
  · rw [List.length_append, List.length_range, List.length_map]
    exact Nat.add_le_add_left (high_odd_count_bound m) _
  · intro a fits
    by_cases few : oddCount a (5*m) ≤ 3*m
    · apply List.mem_append_left
      apply List.mem_range.mpr
      have upper := digit_envelope a (5*m) fits
      have scale : 3^oddCount a (5*m) ≤ 27^m := by
        rw [show 27^m = 3^(3*m) by rw [Nat.pow_mul]]
        exact Nat.pow_le_pow_right (by decide) few
      omega
    · apply List.mem_append_right
      apply List.mem_map_of_mem
      exact List.mem_filter.mpr ⟨List.mem_range.mpr fits, decide_eq_true (by omega)⟩

private theorem nodup_length_le_of_subset {α : Type} [BEq α] [LawfulBEq α] (xs ys : List α)
    (distinct : xs.Nodup) (included : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨absent, tailDistinct⟩ := List.nodup_cons.mp distinct
    have belongs : a ∈ ys := included List.mem_cons_self
    have tail : xs ⊆ ys.erase a := by
      intro b hb
      have different : b ≠ a := fun eq => absent (eq ▸ hb)
      exact (List.mem_erase_of_ne different).mpr (included (List.mem_cons_of_mem _ hb))
    have bound := ih (ys.erase a) tailDistinct tail
    rw [List.length_erase_of_mem belongs] at bound
    have positive := List.length_pos_of_mem belongs
    simp only [List.length_cons]
    omega

/-- Visits of a nonrepeating orbit inject into the output cover by
advancing every visit through the same number of clocks. -/
theorem orbit_visits_below_width (m x : Nat) (times : List Nat) (distinct : times.Nodup)
    (nonrepeating : ∀ i j, iterate x i = iterate x j → i = j)
    (small : ∀ t ∈ times, iterate x t < 2^(5*m)) :
    times.length ≤ 27^m+29^m := by
  obtain ⟨cover, bound, outputs⟩ := five_bit_output_cover m
  let images := times.map (fun t => iterate x (t+5*m))
  have included : images ⊆ cover := by
    intro y hy
    obtain ⟨t, inTimes, eq⟩ := List.mem_map.mp hy
    rw [← eq, iterate_add_steps]
    exact outputs _ (small t inTimes)
  have imageDistinct : images.Nodup := by
    dsimp only [images, List.Nodup]
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (Nat.add_right_cancel
      (nonrepeating _ _ eq))) distinct
  have count := nodup_length_le_of_subset images cover imageDistinct included
  rw [show images.length = times.length by simp only [images, List.length_map]] at count
  exact Nat.le_trans count bound

/-- Every nonrepeating orbit must visit a state outside the width
within as many clocks as there are possible outputs of its machine. -/
theorem nonrepeating_orbit_exits_width (m x : Nat)
    (nonrepeating : ∀ i j, iterate x i = iterate x j → i = j) :
    ∃ t ≤ 27^m+29^m, 2^(5*m) ≤ iterate x t := by
  classical
  let limit := 27^m+29^m
  by_cases leaves : ∃ t ≤ limit, 2^(5*m) ≤ iterate x t
  · exact leaves
  · have stays : ∀ t ∈ List.range (limit+1), iterate x t < 2^(5*m) := by
      intro t ht
      have within := List.mem_range.mp ht
      by_cases large : 2^(5*m) ≤ iterate x t
      · exact (leaves ⟨t, by omega, large⟩).elim
      · omega
    have count := orbit_visits_below_width m x (List.range (limit+1)) List.nodup_range
      nonrepeating stays
    rw [List.length_range] at count
    exact (Nat.not_succ_le_self _ count).elim

/-- A fixed multiplicative head start cannot offset a smaller positive base forever. -/
theorem larger_power_overtakes (a b c : Nat) (positive : 0 < a) (less : a < b) :
    ∃ m, c*a^m < b^m := by
  have bound (m : Nat) : (a+m)*a^m ≤ a*b^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have gain : (a+(m+1))*a ≤ (a+m)*b := calc
        _ = (a+m)*a+a := by rw [← Nat.add_assoc, Nat.add_mul, Nat.one_mul]
        _ ≤ (a+m)*a+(a+m) := by omega
        _ = (a+m)*(a+1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt less)
      calc
        _ = ((a+(m+1))*a)*a^m := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ ((a+m)*b)*a^m := Nat.mul_le_mul_right _ gain
        _ = ((a+m)*a^m)*b := by ac_rfl
        _ ≤ (a*b^m)*b := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]
  let m := a*c
  refine ⟨m, ?_⟩
  have strict : a*c < a+m := by dsimp [m]; omega
  have smaller := Nat.mul_lt_mul_of_pos_right strict (Nat.pow_pos (n := m) positive)
  rw [Nat.mul_assoc] at smaller
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le smaller (bound m))

/-- An eventual growth rate of order `t^(51/50)` is already too small
for a nonrepeating orbit. The hypothesis is in integer form and the
constant can absorb a finite initial segment. -/
theorem polynomial_orbit_bound_forces_repeat (x c : Nat)
    (slow : ∀ t, (iterate x t)^50 ≤ c*(t+1)^51) :
    ∃ i j, i ≠ j ∧ iterate x i = iterate x j := by
  classical
  by_cases repeats : ∃ i j, i ≠ j ∧ iterate x i = iterate x j
  · exact repeats
  · have nonrepeating (i j : Nat) (same : iterate x i = iterate x j) : i = j := by
      by_cases eq : i = j
      · exact eq
      · exact (repeats ⟨i, j, eq, same⟩).elim
    obtain ⟨m, grows⟩ := larger_power_overtakes (29^51) (32^50) (c*3^51)
      (by decide) (by decide)
    obtain ⟨t, within, high⟩ := nonrepeating_orbit_exits_width m x nonrepeating
    have lowPow : 27^m ≤ 29^m := Nat.pow_le_pow_left (by decide) m
    have clock : t+1 ≤ 3*29^m := by
      have positive : 0 < 29^m := Nat.pow_pos (by decide)
      omega
    have top : 32^m ≤ iterate x t := by rwa [Nat.pow_mul] at high
    have bound : (32^50)^m ≤ (c*3^51)*(29^51)^m := calc
      _ = (32^m)^50 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
      _ ≤ (iterate x t)^50 := Nat.pow_le_pow_left top 50
      _ ≤ c*(t+1)^51 := slow t
      _ ≤ c*(3*29^m)^51 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left clock 51)
      _ = _ := by rw [Nat.mul_pow, ← Nat.mul_assoc, ← Nat.pow_mul, Nat.mul_comm m 51, Nat.pow_mul]
    exact (Nat.not_lt_of_ge bound grows).elim

/-- The list of parity bits at consecutive shortcut clocks. -/
def parityBlock (x w : Nat) : List Nat :=
  (List.range w).map (fun t => iterate x t%2)

private theorem fits_through_width (x w h t : Nat) (early : t ≤ h)
    (threshold : 3^h*(x+1) ≤ 2^(h+w)) :
    iterate x t < 2^w := by
  have time : t+(h-t) = h := Nat.add_sub_of_le early
  have scale : 2^t*(iterate x t+1) ≤ 3^t*(x+1) :=
    CollatzMersenneObstacle.shifted_iterate_bound x t
  have fit : 3^t*(x+1) ≤ 2^(t+w) := by
    apply Nat.le_of_mul_le_mul_right (c := 2^(h-t)) _ (Nat.pow_pos (by decide))
    calc
      _ ≤ (3^t*(x+1))*3^(h-t) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = (3^t*3^(h-t))*(x+1) := by ac_rfl
      _ = 3^h*(x+1) := by rw [← Nat.pow_add, time]
      _ ≤ 2^(h+w) := threshold
      _ = _ := by rw [← Nat.pow_add, show h+w = (t+w)+(h-t) by omega]
  have combined : 2^t*(iterate x t+1) ≤ 2^t*2^w := by
    rw [← Nat.pow_add]
    exact Nat.le_trans scale fit
  have below := Nat.le_of_mul_le_mul_left combined (Nat.pow_pos (by decide : 0 < 2))
  omega

/-- If all the first `h+1` states fit in width `w`, a parity-block
cover with at most `h` entries certifies a repeated orbit state. -/
theorem parity_cover_forces_repeat (x w h : Nat) (cover : List (List Nat))
    (threshold : 3^h*(x+1) ≤ 2^(h+w)) (few : cover.length ≤ h)
    (covered : ∀ t ≤ h, parityBlock (iterate x t) w ∈ cover) :
    ∃ i ≤ h, ∃ j ≤ h, i ≠ j ∧ iterate x i = iterate x j := by
  classical
  by_cases repeats : ∃ i ≤ h, ∃ j ≤ h, i ≠ j ∧ iterate x i = iterate x j
  · exact repeats
  · let words := (List.range (h+1)).map (fun t => parityBlock (iterate x t) w)
    have included : words ⊆ cover := by
      intro word member
      obtain ⟨t, inside, rfl⟩ := List.mem_map.mp member
      exact covered t (Nat.le_of_lt_succ (List.mem_range.mp inside))
    have distinct : words.Nodup := by
      dsimp only [words, List.Nodup]
      rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i j hi hj different equalWord
      have leI := Nat.le_of_lt_succ (List.mem_range.mp hi)
      have leJ := Nat.le_of_lt_succ (List.mem_range.mp hj)
      have parities := List.map_inj_left.mp equalWord
      have equal := parity_prefix_injective (iterate x i) (iterate x j) w
        (fun t ht => parities t (List.mem_range.mpr ht))
      rw [Nat.mod_eq_of_lt (fits_through_width x w h i leI threshold),
        Nat.mod_eq_of_lt (fits_through_width x w h j leJ threshold)] at equal
      exact repeats ⟨i, leI, j, leJ, different, equal⟩
    have count := nodup_length_le_of_subset words cover distinct included
    simp only [words, List.length_map, List.length_range] at count
    omega

/-- A cover with only one more block than its width forces a return.
The five-clock growth bound adds at most three bits per block. -/
theorem linear_parity_cover_forces_repeat (x n m : Nat) (fits : x+1 ≤ 2^n)
    (large : n < 2*m) (cover : List (List Nat)) (few : cover.length ≤ n+3*m+1)
    (covered : ∀ t ≤ 5*m, parityBlock (iterate x t) (n+3*m) ∈ cover) :
    ∃ i ≤ 5*m, ∃ j ≤ 5*m, i ≠ j ∧ iterate x i = iterate x j := by
  apply parity_cover_forces_repeat x (n+3*m) (5*m) cover _ (by omega) covered
  calc
    _ ≤ 3^(5*m)*2^n := Nat.mul_le_mul_left _ fits
    _ ≤ 2^(8*m)*2^n := by
      rw [Nat.pow_mul, Nat.pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) m)
    _ = _ := by rw [← Nat.pow_add, show 8*m+n = 5*m+(n+3*m) by omega]

/-- A positive repeating state contracts in multiplier over each
nonzero lap. -/
theorem cycle_multiplier_contracts (x h : Nat) (positive : 0 < x) (period : 0 < h)
    (returns : iterate x h = x) : 3^oddCount x h < 2^h := by
  have scale := scaled_input_le_iterate x h
  rw [returns] at scale
  have le := Nat.le_of_mul_le_mul_right scale positive
  have odd : (3:Nat)^oddCount x h % 2 = 1 := by rw [Nat.pow_mod]; simp
  have even : (2:Nat)^h % 2 = 0 := Nat.two_pow_mod_two_eq_zero.mpr period
  have unequal : 3^oddCount x h ≠ 2^h := by
    intro eq
    rw [eq, even] at odd
    omega
  exact Nat.lt_of_le_of_ne le unequal

/-- The count of odd steps is exactly additive across laps of a
returning trajectory. -/
theorem cycle_laps (x h k : Nat) (returns : iterate x h = x) :
    iterate x (h*k) = x ∧ oddCount x (h*k) = k*oddCount x h := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, iterate_add_steps x (h*k) h, oddCount_add_steps,
      ih.1, ih.2, returns, Nat.succ_mul]
    exact ⟨rfl, rfl⟩

/-- With a correction factor below two, any path to the same endpoint
with the same odd count and fewer clocks starts strictly lower. -/
theorem cheaper_prefix_starts_lower (x y t u : Nat)
    (merge : iterate x t = iterate y u) (oddBalance : oddCount y u = oddCount x t)
    (earlier : u < t) (correction : 2^t*iterate x t < 2*3^oddCount x t*x) :
    y < x := by
  have growth := scaled_input_le_iterate y u
  rw [oddBalance, ← merge] at growth
  have le := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.succ_le_of_lt earlier)
  have twice : 2*(3^oddCount x t*y) < 2*(3^oddCount x t*x) := calc
    _ ≤ 2*(2^u*iterate x t) := Nat.mul_le_mul_left _ growth
    _ = 2^(u+1)*iterate x t := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ 2^t*iterate x t := Nat.mul_le_mul_right _ le
    _ < _ := by simpa only [Nat.mul_assoc] using correction
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left twice)

end CollatzWidthGrowth
