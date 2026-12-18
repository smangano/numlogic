import CollatzWidthGrowth
import CollatzCoefficient
import CollatzUniversalReturn

/-!
# What the finite input forces on an orbit with no repeated states

The width bound controls the entire accumulated additive error on a high
tail. All inequalities use natural numbers, including the geometric sum
over widths. No bound on the duration of that tail is assumed.
-/

namespace CollatzZeroTail

open CollatzDescent CollatzRunDescent CollatzWidthGrowth CollatzCoefficient

def Nonrepeating (n : Nat) : Prop :=
  ∀ i j, iterate n i = iterate n j → i = j

private def below (n m : Nat) (ts : List Nat) : List Nat :=
  ts.filter (fun i => decide (iterate n i < 32^m))

private theorem shell_step (n m D : Nat) (w : Nat → Nat) (ts : List Nat)
    (cost : ∀ i ∈ ts, w i * iterate n i ≤ D) :
    32^m * ((below n (m+1) ts).map w).sum ≤
      32^m * ((below n m ts).map w).sum + (below n (m+1) ts).length * D := by
  induction ts with
  | nil => simp [below]
  | cons i ts ih =>
    have tail := ih (fun j hj => cost j (List.mem_cons_of_mem i hj))
    have here := cost i List.mem_cons_self
    have larger : 32^m ≤ 32^(m+1) := Nat.pow_le_pow_right (by decide) (by omega)
    by_cases small : iterate n i < 32^m
    · have big := Nat.lt_of_lt_of_le small larger
      simp only [below, List.filter_cons, decide_eq_true small, decide_eq_true big,
        ↓reduceIte, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add,
        Nat.succ_mul] at tail ⊢
      omega
    · by_cases big : iterate n i < 32^(m+1)
      · have paid : 32^m * w i ≤ D := by
          rw [Nat.mul_comm]
          exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_not_gt small)) here
        simp only [below, List.filter_cons, decide_eq_false small, decide_eq_true big,
          Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, List.length_cons,
          Nat.mul_add, Nat.succ_mul] at tail ⊢
        omega
      · simpa [below, small, big, List.filter_cons] using tail

/-- Each shell [32^m, 32^(m+1)) contributes at most
58 · (29/32)^m · D. The unused geometric tail is kept on the left. -/
private theorem shell_budget (n L D B : Nat) (w : Nat → Nat) (ts : List Nat)
    (distinct : ts.Nodup) (inj : Nonrepeating n)
    (high : ∀ i ∈ ts, 32^L ≤ iterate n i)
    (cost : ∀ i ∈ ts, w i * iterate n i ≤ D)
    (budget : 640 * (29^L * D) ≤ 32^L * B) (k : Nat) :
    let m := L+k
    32^m * ((below n m ts).map w).sum + 640 * (29^m * D) ≤ 32^m * B := by
  induction k with
  | zero =>
    have empty : below n L ts = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i mem
      obtain ⟨hi, lo⟩ := List.mem_filter.mp mem
      exact Nat.not_lt_of_ge (high i hi) (of_decide_eq_true lo)
    simpa [empty] using budget
  | succ k ih =>
    let m := L+k
    have count := orbit_visits_below_width (m+1) n (below n (m+1) ts)
      (distinct.sublist List.filter_sublist) inj (by
        intro i mem
        rw [Nat.pow_mul]
        exact of_decide_eq_true (List.mem_filter.mp mem).2)
    have power : 27^(m+1) ≤ 29^(m+1) := Nat.pow_le_pow_left (by decide) _
    have cap : (below n (m+1) ts).length * D ≤ 58 * (29^m * D) := by
      rw [Nat.pow_succ 29] at count power
      have len : (below n (m+1) ts).length ≤ 58 * 29^m := by omega
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ len
    have stepBound := shell_step n m D w ts cost
    change 32^m * ((below n m ts).map w).sum + 640 * (29^m * D) ≤ 32^m * B at ih
    change 32^(m+1) * ((below n (m+1) ts).map w).sum +
      640 * (29^(m+1) * D) ≤ 32^(m+1) * B
    rw [Nat.pow_succ', Nat.pow_succ' (m := 29), Nat.mul_assoc 32,
      Nat.mul_assoc 29, Nat.mul_assoc 32]
    omega

private theorem fits_some_width (n : Nat) (ts : List Nat) :
    ∃ k, ∀ i ∈ ts, iterate n i < 32^k := by
  induction ts with
  | nil => exact ⟨0, by simp⟩
  | cons i ts ih =>
    obtain ⟨k, bound⟩ := ih
    refine ⟨iterate n i+k, ?_⟩
    intro j mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 32) _)
          (Nat.pow_le_pow_right (by decide) (by omega)))
    · exact Nat.lt_of_lt_of_le (bound j later) (Nat.pow_le_pow_right (by decide) (by omega))

/-- Integer form of a reciprocal-sum bound, with an arbitrary common
numerator D and an arbitrary finite selection of distinct times. -/
theorem weighted_visits (n L D B : Nat) (w : Nat → Nat) (ts : List Nat)
    (distinct : ts.Nodup) (inj : Nonrepeating n)
    (high : ∀ i ∈ ts, 32^L ≤ iterate n i)
    (cost : ∀ i ∈ ts, w i * iterate n i ≤ D)
    (budget : 640 * (29^L * D) ≤ 32^L * B) :
    (ts.map w).sum ≤ B := by
  obtain ⟨k, bound⟩ := fits_some_width n ts
  have allTimes : below n (L+k) ts = ts := by
    apply List.filter_eq_self.mpr
    intro i hi
    exact decide_eq_true (Nat.lt_of_lt_of_le (bound i hi)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have est := shell_budget n L D B w ts distinct inj high cost budget k
  dsimp only at est
  rw [allTimes] at est
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) est)
    (Nat.pow_pos (by decide))

private theorem scale_sum (a : Nat) (w : Nat → Nat) (ts : List Nat) :
    (ts.map (fun i => a * w i)).sum = a * (ts.map w).sum := by
  induction ts with
  | nil => simp
  | cons i ts ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

/-- Express the scaled carry as a sum of charges. Each charge times
its input is at most the scaled final numerator. -/
private theorem carry_charges (n a t : Nat) :
    ∃ w : Nat → Nat, ((List.range t).map w).sum = a * carry n t ∧
      ∀ i < t, w i * iterate n i ≤ a * (2^t * iterate n t) := by
  induction t with
  | zero => exact ⟨fun _ => 0, by simp [carry], by simp⟩
  | succ t ih =>
    obtain ⟨w, total, bound⟩ := ih
    let x := iterate n t
    let r := stepScale x
    let v := fun i => if i < t then r * w i else a * (2^t * (x%2))
    have next : r * x ≤ 2 * step x := by
      dsimp [r]
      unfold stepScale step
      split <;> omega
    have increase : r * (a * (2^t * iterate n t)) ≤ a * (2^(t+1) * iterate n (t+1)) := by
      rw [iterate_add_steps n t 1, Nat.pow_succ]
      calc
        _ = a * (2^t * (r * x)) := by dsimp [x]; ac_rfl
        _ ≤ a * (2^t * (2 * step x)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ next)
        _ = _ := by rw [← Nat.mul_assoc (2^t)]; rfl
    refine ⟨v, ?_, ?_⟩
    · have old : (List.range t).map v = (List.range t).map (fun i => r * w i) := by
        apply List.map_congr_left
        intro i hi
        exact if_pos (List.mem_range.mp hi)
      rw [List.range_succ, List.map_append, old, List.sum_append, scale_sum, total,
        List.map_singleton, List.sum_cons, List.sum_nil, Nat.add_zero, carry, Nat.mul_add]
      have last : v t = a * (2^t * (x%2)) := if_neg (by omega)
      rw [last, Nat.mul_left_comm r]
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · have le : x%2 ≤ r := by unfold r stepScale; split <;> omega
        have last : v i = a * (2^i * (x%2)) := if_neg (by omega)
        rw [last]
        apply Nat.le_trans _ increase
        calc
          _ ≤ (a * (2^i * r)) * x := Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le))
          _ = _ := by dsimp [x]; ac_rfl
      · have earlier : v i = r * w i := if_pos lt
        rw [earlier, Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left r (bound i lt)) increase

/-- For a high nonrepeating tail the true multiplier is at most
(1 + 1/d) times the parity multiplier, uniformly over all durations.
The threshold can be chosen independently of the orbit. -/
theorem high_tail_correction (n L d t : Nat) (inj : Nonrepeating n)
    (high : ∀ i < t, 32^L ≤ iterate n i)
    (threshold : 640 * (29^L * (d+1)) ≤ 32^L) :
    d * (2^t * iterate n t) ≤ (d+1) * (3^oddCount n t * n) := by
  obtain ⟨w, total, cost⟩ := carry_charges n (d+1) t
  have paid := weighted_visits n L ((d+1) * (2^t * iterate n t)) (2^t * iterate n t)
    w (List.range t) List.nodup_range inj
    (fun i hi => high i (List.mem_range.mp hi))
    (fun i hi => cost i (List.mem_range.mp hi)) (by
      rw [← Nat.mul_assoc (29^L), ← Nat.mul_assoc 640]
      exact Nat.mul_le_mul_right _ threshold)
  rw [total, iterate_with_carry, Nat.succ_mul] at paid
  rw [iterate_with_carry, Nat.mul_add, Nat.succ_mul]
  omega

theorem Nonrepeating.shift {n : Nat} (inj : Nonrepeating n) (i : Nat) :
    Nonrepeating (iterate n i) := by
  intro a b same
  rw [← iterate_add_steps, ← iterate_add_steps] at same
  exact Nat.add_left_cancel (inj _ _ same)

/-- A nonrepeating sequence of natural numbers eventually leaves every
finite interval for good. The threshold time is not specified. -/
theorem eventually_above (n B : Nat) (inj : Nonrepeating n) :
    ∃ t, ∀ i ≥ t, B ≤ iterate n i := by
  induction B with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨t, beyond⟩ := ih
    by_cases hit : ∃ k, iterate n k = B
    · obtain ⟨k, hk⟩ := hit
      refine ⟨t+k+1, fun i hi => ?_⟩
      have low := beyond i (by omega)
      have ne : iterate n i ≠ B := fun eq => (show i ≠ k by omega) (inj i k (eq.trans hk.symm))
      omega
    · exact ⟨t, fun i hi => Nat.lt_of_le_of_ne (beyond i hi) (fun eq => hit ⟨i, eq.symm⟩)⟩

/-- From a start below half the width, cross the midpoint for the
last time. The shortcut map cannot overshoot three quarters. -/
private theorem last_crossing (n W : Nat) (inj : Nonrepeating n) (small : 2*n < W) :
    ∃ b, 4 * iterate n b ≤ 3*W ∧ ∀ i, W ≤ 2 * iterate (iterate n b) i := by
  obtain ⟨t, high⟩ := eventually_above n W inj
  have tail : ∀ j ≥ t, W ≤ 2 * iterate n j := fun j hj => by have := high j hj; omega
  clear high
  induction t with
  | zero => have := tail 0 (by decide); rw [iterate_zero] at this; omega
  | succ t ih =>
    by_cases prev : W ≤ 2 * iterate n t
    · exact ih (fun j hj => by
        rcases Nat.eq_or_lt_of_le hj with rfl | gt
        · exact prev
        · exact tail j gt)
    · refine ⟨t+1, ?_, fun i => ?_⟩
      · rw [iterate_add_steps n t 1]
        change 4 * step (iterate n t) ≤ 3*W
        unfold step
        split <;> omega
      · rw [← iterate_add_steps]
        exact tail _ (by omega)

private theorem top_half_bound (W n t : Nat) (wide : 32^97 ≤ W) (inj : Nonrepeating n)
    (entry : 4*n ≤ 3*W) (high : ∀ i, W ≤ 2 * iterate n i)
    (slope : 8 * 3^oddCount n t ≤ 9 * 2^t) :
    iterate n t < W := by
  have close := high_tail_correction n 96 8 t inj
    (fun i _ => by have := high i; omega) (by decide)
  have bound : 64 * iterate n t ≤ 81 * n := by
    apply Nat.le_of_mul_le_mul_left (c := 2^t) _ (Nat.two_pow_pos _)
    have scaled := Nat.mul_le_mul_right n slope
    rw [Nat.mul_assoc, Nat.mul_assoc 9] at scaled
    rw [Nat.mul_left_comm (2^t) 64, Nat.mul_left_comm (2^t) 81]
    omega
  omega

/-- A relaxed coefficient test at scale m. It even accepts a small
positive multiplicative gain. -/
def NearReturn (m y : Nat) : Prop :=
  let A := 9 * (27^m + 29^m)
  ∃ u, 0 < u ∧ A * 3^oddCount y u ≤ (A+1) * 2^u

private theorem extend_slope (n t u C k : Nat) (pos : 0 < C) (le : k ≤ C)
    (past : 8*C * 3^oddCount n t ≤ (8*C+k) * 2^t)
    (future : 9*C * 3^oddCount (iterate n t) u ≤ (9*C+1) * 2^u) :
    8*C * 3^oddCount n (t+u) ≤ (8*C+(k+1)) * 2^(t+u) := by
  have step : (8*C+k) * (9*C+1) ≤ (8*C+(k+1)) * (9*C) := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc (8*C) k 1,
      Nat.add_mul (8*C+k) 1, Nat.one_mul]
    omega
  rw [oddCount_add_steps, Nat.pow_add 3, Nat.pow_add 2]
  apply Nat.le_of_mul_le_mul_right (c := 9*C) _ (by omega)
  calc
    _ = (8*C * 3^oddCount n t) * (9*C * 3^oddCount (iterate n t) u) := by ac_rfl
    _ ≤ ((8*C+k) * 2^t) * ((9*C+1) * 2^u) := Nat.mul_le_mul past future
    _ = ((8*C+k) * (9*C+1)) * (2^t * 2^u) := by ac_rfl
    _ ≤ ((8*C+(k+1)) * (9*C)) * (2^t * 2^u) := Nat.mul_le_mul_right _ step
    _ = _ := by ac_rfl

/-- If the near-return test always works in the upper half of a width,
concatenating k certificates gives k+1 distinct visits below that width. -/
private theorem chain (m W n k : Nat) (wide : 32^97 ≤ W) (inj : Nonrepeating n)
    (entry : 4*n ≤ 3*W) (high : ∀ i, W ≤ 2 * iterate n i)
    (passes : ∀ i, iterate n i < W → NearReturn m (iterate n i))
    (limit : k ≤ 27^m+29^m) :
    let C := 27^m+29^m
    ∃ t : Nat, ∃ ts : List Nat, ts.Nodup ∧ ts.length = k+1 ∧
      (∀ i ∈ ts, i ≤ t ∧ iterate n i < W) ∧
      8*C * 3^oddCount n t ≤ (8*C+k) * 2^t := by
  let C := 27^m+29^m
  have pos : 0 < C := Nat.add_pos_left (Nat.pow_pos (by decide)) _
  have fits (j t : Nat) (le : j ≤ C) (bound : 8*C * 3^oddCount n t ≤ (8*C+j) * 2^t) :
      iterate n t < W := by
    apply top_half_bound W n t wide inj entry high
    apply Nat.le_of_mul_le_mul_left (c := C) _ pos
    calc
      _ = 8*C * 3^oddCount n t := by ac_rfl
      _ ≤ (8*C+j) * 2^t := bound
      _ ≤ 9*C * 2^t := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ac_rfl
  induction k with
  | zero =>
    have first := fits 0 0 (Nat.zero_le _) (by simp)
    exact ⟨0, [0], by simp, rfl, by simpa using first, by simp⟩
  | succ k ih =>
    obtain ⟨t, ts, distinct, count, prev, bound⟩ := ih (by omega)
    obtain ⟨u, later, next⟩ := passes t (fits k t (by omega) bound)
    have full := extend_slope n t u C k pos (by omega) bound next
    have inside := fits (k+1) (t+u) limit full
    refine ⟨t+u, (t+u) :: ts, List.nodup_cons.mpr ⟨?_, distinct⟩, by simp [count], ?_, full⟩
    · intro mem
      have := (prev _ mem).1
      omega
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | earlier
      · exact ⟨Nat.le_refl _, inside⟩
      · obtain ⟨le, small⟩ := prev i earlier
        exact ⟨by omega, small⟩

/-- Every nonrepeating orbit must have a point in the top half of
any sufficiently large interval [0,W) where every nonempty prefix expands
by more than 1 + 1/(9·(27^m+29^m)). The witness lies on that orbit. -/
theorem barrier_in_band (x W m : Nat) (inj : Nonrepeating x)
    (wide : 32^97 ≤ W) (width : W ≤ 32^m) (small : 2*x < W) :
    ∃ i, W ≤ 2 * iterate x i ∧ iterate x i < W ∧ ¬ NearReturn m (iterate x i) := by
  classical
  obtain ⟨b, entry, high⟩ := last_crossing x W inj small
  let n := iterate x b
  have tail : Nonrepeating n := inj.shift b
  by_cases witness : ∃ i, iterate n i < W ∧ ¬ NearReturn m (iterate n i)
  · obtain ⟨i, belowWidth, fails⟩ := witness
    exact ⟨b+i, by rw [iterate_add_steps]; exact ⟨high i, belowWidth, fails⟩⟩
  · have passes (i : Nat) (h : iterate n i < W) : NearReturn m (iterate n i) :=
      Classical.byContradiction (fun no => witness ⟨i, h, no⟩)
    obtain ⟨_, ts, distinct, count, prev, _⟩ :=
      chain m W n (27^m+29^m) wide tail entry high passes (Nat.le_refl _)
    have cap := orbit_visits_below_width m n ts distinct tail (by
      intro i hi
      rw [Nat.pow_mul]
      exact Nat.lt_of_lt_of_le (prev i hi).2 width)
    omega

/-- In particular, a witness to the barrier never meets 7/13.
The stronger rational bound uses 3^41 < 2^65. -/
theorem barrier_odd_surplus (m y : Nat) (fails : ¬ NearReturn m y)
    (j : Nat) (pos : 0 < j) : 41*j < 65*oddCount y j ∧ 7*j < 13*oddCount y j := by
  have large : 2^j < 3^oddCount y j := Nat.lt_of_not_ge (fun le =>
    fails ⟨j, pos, Nat.mul_le_mul (Nat.le_succ _) le⟩)
  have strong : 41*j < 65*oddCount y j := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [Nat.mul_comm 41 j, Nat.pow_mul, Nat.pow_mul]
    have power := Nat.pow_lt_pow_left large (by decide : 41 ≠ 0)
    rw [← Nat.pow_mul 3, Nat.mul_comm (oddCount y j) 41, Nat.pow_mul 3] at power
    exact Nat.lt_of_lt_of_le power (Nat.pow_le_pow_left (by decide) _)
  exact ⟨strong, by omega⟩

set_option exponentiation.threshold 512 in
/-- In every sufficiently large exact bit length w, the same orbit
contains an input that fails the relaxed test at every future time. -/
theorem barrier_in_every_width (x w : Nat) (inj : Nonrepeating x)
    (wide : 485 ≤ w) (small : 2*x < 2^w) :
    ∃ i, 2^w ≤ 2 * iterate x i ∧ iterate x i < 2^w ∧
      ¬ NearReturn ((w+4)/5) (iterate x i) := by
  apply barrier_in_band x (2^w) _ inj _ _ small
  · rw [show 32 = 2^5 by decide, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (i := 5*97) (j := w) (by decide : 0 < 2) wide
  · rw [show 32 = 2^5 by decide, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Every future state of such an input exceeds its initial value by
more than the initial value divided by 9·(27^m+29^m). -/
theorem barrier_height (m y : Nat) (positive : 0 < y) (fails : ¬ NearReturn m y)
    (t : Nat) (pos : 0 < t) :
    let A := 9 * (27^m + 29^m)
    (A+1)*y < A * iterate y t := by
  let A := 9 * (27^m + 29^m)
  change (A+1)*y < A * iterate y t
  have gain : (A+1)*2^t < A * 3^oddCount y t :=
    Nat.lt_of_not_ge (fun le => fails ⟨t, pos, le⟩)
  apply Nat.lt_of_mul_lt_mul_left (a := 2^t)
  calc
    _ = ((A+1)*2^t)*y := by ac_rfl
    _ < (A * 3^oddCount y t)*y := Nat.mul_lt_mul_of_pos_right gain positive
    _ = A * (3^oddCount y t * y) := Nat.mul_assoc _ _ _
    _ ≤ A * (2^t * iterate y t) := Nat.mul_le_mul_left _ (scaled_input_le_iterate y t)
    _ = _ := by ac_rfl

/-- A divergent orbit eventually beats each fixed multiplier, even
at clocks selected adversarially far apart. -/
theorem multiplier_escapes (x M : Nat) (inj : Nonrepeating x) :
    ∃ N, ∀ j ≥ N, M * 2^j < 3^oddCount x j := by
  obtain ⟨b, high⟩ := eventually_above x (32^96) inj
  let n := iterate x b
  have tail : Nonrepeating n := inj.shift b
  obtain ⟨T, huge⟩ := eventually_above n (9 * (M * 2^b * n) + 1) tail
  refine ⟨b+T, fun j hj => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ j by omega)
  have height : 9 * (M * 2^b * n) < iterate n t := huge t (by omega)
  have close := high_tail_correction n 96 8 t tail
    (fun i _ => by dsimp [n]; rw [← iterate_add_steps]; exact high _ (by omega)) (by decide)
  have strict : M * 2^(b+t) < 3^oddCount n t := by
    apply Nat.lt_of_mul_lt_mul_right (a := n)
    apply Nat.lt_of_mul_lt_mul_left (a := 9)
    calc
      _ = 2^t * (9 * (M * 2^b * n)) := by rw [Nat.pow_add]; ac_rfl
      _ < 2^t * iterate n t := Nat.mul_lt_mul_of_pos_left height (Nat.two_pow_pos _)
      _ ≤ 9 * (3^oddCount n t * n) := by omega
  rw [oddCount_add_steps]
  exact Nat.lt_of_lt_of_le strict (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))

/-- Only an unbounded set of widths is tested. There is no deadline
on the witness time for an individual integer. -/
def SparseTests : Prop :=
  ∀ r : Nat, ∃ W ≥ r, ∃ m : Nat, W ≤ 32^m ∧
    ∀ y : Nat, W ≤ 2*y → y < W → NearReturn m y

/-- A sparse sequence of successful bands rules out every escaping orbit. -/
theorem repeats_of_sparse_tests (tests : SparseTests) (x : Nat) :
    ∃ i j, i < j ∧ iterate x i = iterate x j := by
  classical
  by_cases repeats : ∃ i j, i < j ∧ iterate x i = iterate x j
  · exact repeats
  · have inj : Nonrepeating x := by
      intro i j eq
      rcases Nat.lt_trichotomy i j with lt | same | gt
      · exact (repeats ⟨_, _, lt, eq⟩).elim
      · exact same
      · exact (repeats ⟨_, _, gt, eq.symm⟩).elim
    obtain ⟨W, large, m, width, passes⟩ := tests (32^97+2*x)
    obtain ⟨i, lo, hi, fails⟩ := barrier_in_band x W m inj (by omega) width (by omega)
    exact (fails (passes _ lo hi)).elim

private theorem positive_iterate (x i : Nat) (hx : 0 < x) : 0 < iterate x i := by
  apply Nat.pos_of_ne_zero
  intro zero
  have bound := scaled_input_le_iterate x i
  rw [zero, Nat.mul_zero] at bound
  exact Nat.not_lt_of_ge bound (Nat.mul_pos (Nat.pow_pos (by decide)) hx)

/-- Even if an orbit enters a cycle above its seed, sufficiently
many laps make the multiplier smaller than one. -/
theorem coefficient_drop_of_repeat (x i j : Nat) (hx : 0 < x)
    (lt : i < j) (eq : iterate x i = iterate x j) :
    ∃ t, 0 < t ∧ 3^oddCount x t < 2^t := by
  let y := iterate x i
  let p := j-i
  have positive : 0 < y := positive_iterate x i hx
  have lap : iterate y p = y := by
    dsimp [y,p]
    rw [← iterate_add_steps, Nat.add_sub_of_le (by omega), eq]
  have contracts := cycle_multiplier_contracts y p positive (by dsimp [p]; omega) lap
  obtain ⟨k, overtakes⟩ := larger_power_overtakes _ _ (3^oddCount x i)
    (Nat.pow_pos (by decide)) contracts
  have drop : 3^oddCount x (i+p*k) < 2^(i+p*k) := by
    rw [oddCount_add_steps, Nat.pow_add 3, (cycle_laps y p k lap).2,
      Nat.mul_comm k, Nat.pow_mul 3]
    exact Nat.lt_of_lt_of_le overtakes (by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  refine ⟨_, ?_, drop⟩
  exact Nat.pos_of_ne_zero (fun zero => by rw [zero] at drop; simp at drop)

/-- Successful bands at arbitrarily large scales are equivalent to
eventual periodicity of all positive orbits, including possible cycles
other than the one through 1. -/
theorem sparse_iff_repetition :
    SparseTests ↔ ∀ x : Nat, 0 < x → ∃ i j, i < j ∧ iterate x i = iterate x j := by
  constructor
  · exact fun tests x _ => repeats_of_sparse_tests tests x
  · intro repeats r
    have enough : r < 32^(r+1) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 32) _)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    refine ⟨32^(r+1), Nat.le_of_lt enough, r+1, Nat.le_refl _, fun y lo _ => ?_⟩
    have hy : 0 < y := by omega
    obtain ⟨i, j, lt, eq⟩ := repeats y hy
    obtain ⟨t, pos, drop⟩ := coefficient_drop_of_repeat y i j hy lt eq
    exact ⟨t, pos, Nat.mul_le_mul (Nat.le_succ _) (Nat.le_of_lt drop)⟩

def CyclesReachOne : Prop :=
  ∀ y p : Nat, 0 < y → 0 < p → iterate y p = y → ∃ t, iterate y t = 1

/-- The relaxed multiplier inequality is enough to exclude divergence.
A nontrivial cycle would pass it, so the cycle hypothesis is explicit. -/
theorem universal_return_iff_sparse_and_cycles :
    (∀ n : Nat, 1 < n → ∃ j, 0 < j ∧ 13 * oddCount n j ≤ 7 * j) ↔
    SparseTests ∧ CyclesReachOne := by
  rw [CollatzUniversalReturn.unrestricted_return_iff_collatz]
  constructor
  · intro all
    refine ⟨?_, fun y _ hy _ _ => all y hy⟩
    apply sparse_iff_repetition.mpr
    intro x hx
    obtain ⟨t, hit⟩ := all x hx
    exact ⟨t, t+2, by omega, by rw [iterate_add_steps, hit]; rfl⟩
  · rintro ⟨tests, cycles⟩ x hx
    obtain ⟨i, j, lt, eq⟩ := repeats_of_sparse_tests tests x
    have positive := positive_iterate x i hx
    have lap : iterate (iterate x i) (j-i) = iterate x i := by
      rw [← iterate_add_steps, Nat.add_sub_of_le (by omega), eq]
    obtain ⟨t, hit⟩ := cycles _ _ positive (by omega) lap
    exact ⟨i+t, (iterate_add_steps x i t).trans hit⟩

end CollatzZeroTail
