import CollatzDescent

/-!
# First descent from a bit-length bucket

`reachesOne_iff_bucketBounds` gives the precise equivalence with Collatz.
`mersenne_delay` puts a lower bound on any proposed worst-case horizon.
`observedBound_exact` certifies the finite Mathematica table in both directions.

To check both modules from the project root with Lean 4.29:

```sh
build_dir=$(mktemp -d)
lean -o "$build_dir/CollatzDescent.olean" CollatzDescent.lean
LEAN_PATH="$build_dir" lean CollatzBucketBounds.lean
```
-/

namespace CollatzBucketBounds
open CollatzDescent

theorem iterate_add (n a b : Nat) : iterate n (a+b) = iterate (iterate n a) b := by
  induction a generalizing n with
  | zero => simp [iterate]
  | succ a ih => rw [Nat.succ_add]; exact ih (step n)

theorem step_positive {n : Nat} (hn : 0<n) : 0 < step n := by
  unfold step
  split <;> omega

theorem iterate_positive {n : Nat} (hn : 0<n) (t : Nat) : 0 < iterate n t := by
  induction t generalizing n with
  | zero => exact hn
  | succ t ih => exact ih (step_positive hn)

def BucketDescent : Prop :=
  ∀ k n : Nat, 2 ^ (k + 1) ≤ n → n < 2 ^ (k + 2) →
    ∃ t, iterate n t < 2 ^ (k + 1)

def HasBucketBounds : Prop :=
  ∀ k : Nat, ∃ bound, ∀ n : Nat, 2 ^ (k + 1) ≤ n → n < 2 ^ (k + 2) →
    ∃ t ≤ bound, iterate n t < 2 ^ (k + 1)

theorem exists_uniform_bound (P : Nat → Nat → Prop) (N : Nat)
    (each : ∀ n < N, ∃ t, P n t) :
    ∃ bound, ∀ n < N, ∃ t ≤ bound, P n t := by
  induction N with
  | zero => exact ⟨0, by omega⟩
  | succ N ih =>
    obtain ⟨b, hb⟩ := ih (fun n hn => each n (by omega))
    obtain ⟨r, hr⟩ := each N (by omega)
    refine ⟨max b r, ?_⟩
    intro n hn
    by_cases h : n < N
    · obtain ⟨t, ht, hP⟩ := hb n h
      exact ⟨t, Nat.le_trans ht (Nat.le_max_left _ _), hP⟩
    · have eq : n = N := by omega
      exact ⟨r, Nat.le_max_right _ _, eq ▸ hr⟩

theorem bucketDescent_iff_bounds : BucketDescent ↔ HasBucketBounds := by
  constructor
  · intro desc k
    have each : ∀ n < 2 ^ (k + 2), ∃ t, 2 ^ (k + 1) ≤ n → iterate n t < 2 ^ (k + 1) := by
      intro n hhi
      by_cases hlo : 2 ^ (k + 1) ≤ n
      · obtain ⟨t, ht⟩ := desc k n hlo hhi
        exact ⟨t, fun _ => ht⟩
      · exact ⟨0, fun h => False.elim (hlo h)⟩
    obtain ⟨bound, hb⟩ := exists_uniform_bound _ _ each
    refine ⟨bound, ?_⟩
    intro n hlo hhi
    obtain ⟨t, ht, h⟩ := hb n hhi
    exact ⟨t, ht, h hlo⟩
  · intro bounds k n hlo hhi
    obtain ⟨b, hb⟩ := bounds k
    obtain ⟨t, _, ht⟩ := hb n hlo hhi
    exact ⟨t, ht⟩

theorem reachesOne_iff_bucketDescent :
    (∀ n : Nat, 0 < n → ∃ t, iterate n t = 1) ↔ BucketDescent := by
  constructor
  · intro reaches k n hlo _
    have hpow : 0 < (2 : Nat) ^ k := Nat.pow_pos (by decide)
    have lo : 1 < (2 : Nat) ^ (k + 1) := by rw [Nat.pow_succ]; omega
    obtain ⟨t, ht⟩ := reaches n (by omega)
    exact ⟨t, by omega⟩
  · intro desc
    have bounded : ∀ k n : Nat, 0 < n → n < 2 ^ (k+1) → ∃ t, iterate n t = 1 := by
      intro k
      induction k with
      | zero =>
        intro n hn hbound
        have : n < 2 := hbound
        exact ⟨0, by simpa [iterate] using (show n = 1 by omega)⟩
      | succ k ih =>
        intro n hn hbound
        by_cases hlo : n < 2 ^ (k+1)
        · exact ih n hn hlo
        · obtain ⟨t, htlo⟩ := desc k n (by omega) hbound
          obtain ⟨u, hu⟩ := ih _ (iterate_positive hn t) htlo
          exact ⟨t+u, (iterate_add n t u).trans hu⟩
    intro n hn
    exact bounded n n hn (Nat.lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self)

theorem reachesOne_iff_bucketBounds :
    (∀ n : Nat, 0 < n → ∃ t, iterate n t = 1) ↔ HasBucketBounds :=
  reachesOne_iff_bucketDescent.trans bucketDescent_iff_bounds

theorem step_before_even (m : Nat) (hm : 0 < m) :
    step (2*m-1) = 3*m-1 := by
  have odd : (2*m-1)%2 ≠ 0 := by omega
  simp [step, odd]
  omega

theorem odd_prefix (d u : Nat) (hu : 0 < u) :
    iterate (2^d*u-1) d = 3^d*u-1 := by
  induction d generalizing u with
  | zero => simp [iterate]
  | succ d ih =>
    have hm : 0 < 2^d*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
    have he : 2^(d+1)*u-1 = 2*(2^d*u)-1 := by
      rw [Nat.pow_succ]
      ac_rfl
    have hs : step (2^(d+1)*u-1) = 2^d*(3*u)-1 := by
      rw [he, step_before_even _ hm]
      ac_rfl
    rw [iterate, hs, ih (3*u) (by omega), Nat.pow_succ]
    ac_rfl

theorem mersenne_prefix (k t : Nat) (ht : t ≤ k) :
    iterate (2^k-1) t = 3^t*2^(k-t)-1 := by
  have hpow : (2:Nat)^k = (2:Nat)^t*2^(k-t) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le ht]
  rw [hpow, odd_prefix t (2^(k-t)) (Nat.pow_pos (by decide))]

theorem mersenne_below_excluded (k t : Nat) (hk : 1 ≤ k) (ht : t ≤ k) :
    2^(k-1) ≤ iterate (2^k-1) t := by
  have hp := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) t
  have hbig : (2:Nat)^k ≤ (3:Nat)^t*2^(k-t) := by
    conv => lhs; rw [← Nat.add_sub_of_le ht, Nat.pow_add]
    exact Nat.mul_le_mul_right _ hp
  have hpow : (2:Nat)^k = (2:Nat)^(k-1)*2 := by
    conv => lhs; rw [← Nat.sub_add_cancel hk, Nat.pow_succ]
  have hpos : 0 < (2:Nat)^(k-1) := Nat.pow_pos (by decide)
  rw [mersenne_prefix k t ht]
  omega

theorem step_at_least_half (n : Nat) : n ≤ 2 * step n := by
  unfold step
  split <;> omega

theorem iterate_at_least_div_pow (n t : Nat) : n ≤ 2^t * iterate n t := by
  induction t generalizing n with
  | zero => simp [iterate]
  | succ t ih =>
    calc
      n ≤ 2 * step n := step_at_least_half n
      _ ≤ 2 * (2^t * iterate (step n) t) := Nat.mul_le_mul_left _ (ih (step n))
      _ = 2^(t+1) * iterate n (t+1) := by rw [Nat.pow_succ, iterate]; ac_rfl

theorem mersenne_delay (k extra t : Nat) (hk : 1 ≤ k) (ht : t ≤ k+extra)
    (large : 2^(k-1+extra) ≤ 3^k-1) :
    2^(k-1) ≤ iterate (2^k-1) t := by
  by_cases early : t ≤ k
  · exact mersenne_below_excluded k t hk early
  · let s := t-k
    have ht' : t = k+s := by dsimp [s]; omega
    have hs : s ≤ extra := by dsimp [s]; omega
    have hmul : (2:Nat)^(k-1) * 2^s ≤ 3^k-1 := by
      rw [← Nat.pow_add]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) large
    have half := iterate_at_least_div_pow (3^k-1) s
    have hcore : iterate (2^k-1) k = 3^k-1 := by
      simpa using mersenne_prefix k k (Nat.le_refl _)
    rw [ht', iterate_add, hcore]
    by_cases low : iterate (3^k-1) s < 2^(k-1)
    · have hh : 2^s * iterate (3^k-1) s < 2^s * 2^(k-1) :=
        Nat.mul_lt_mul_of_pos_left low (Nat.pow_pos (by decide))
      rw [Nat.mul_comm (2^s) (2^(k-1))] at hh
      omega
    · omega

theorem no_global_constant_bound (bound : Nat) :
    ∃ k n : Nat, 2^(k+1) ≤ n ∧ n < 2^(k+2) ∧
      ∀ t ≤ bound, 2^(k+1) ≤ iterate n t := by
  let k := bound + 2
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hp : 0 < (2:Nat)^(k-1) := Nat.pow_pos (by decide)
  have he : (2:Nat)^k = (2:Nat)^(k-1)*2 := by
    conv => lhs; rw [← Nat.sub_add_cancel hk, Nat.pow_succ]
  refine ⟨bound, 2^k-1, ?_, ?_, ?_⟩
  · change 2^(k-1) ≤ 2^k-1
    omega
  · change 2^k-1 < 2^k
    omega
  · intro t ht
    exact mersenne_below_excluded k t hk (by dsimp [k]; omega)


/-- Whether the orbit first reaches a value below the cutoff within the given fuel. -/
def dropsWithin (cutoff n : Nat) : Nat → Bool
  | 0 => decide (n < cutoff)
  | t + 1 => decide (n < cutoff) || dropsWithin cutoff (step n) t

theorem dropsWithin_iff (cutoff n bound : Nat) :
    dropsWithin cutoff n bound = true ↔ ∃ t ≤ bound, iterate n t < cutoff := by
  induction bound generalizing n with
  | zero =>
    simp [dropsWithin, iterate]
  | succ bound ih =>
    simp only [dropsWithin, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · intro h
      rcases h with below | later
      · exact ⟨0, Nat.zero_le _, below⟩
      · obtain ⟨t, ht, below⟩ := later
        exact ⟨t+1, by omega, below⟩
    · intro h
      obtain ⟨t, ht, below⟩ := h
      cases t with
      | zero => exact Or.inl below
      | succ t => exact Or.inr ⟨t, by omega, below⟩

/-- Check a block of 2^width consecutive starts. Splitting in half keeps
    reduction depth small when Lean independently evaluates the certificate. -/
def checkBlock (cutoff bound start : Nat) : Nat → Bool
  | 0 => dropsWithin cutoff start bound
  | width + 1 =>
    checkBlock cutoff bound start width &&
      checkBlock cutoff bound (start + 2^width) width

theorem checkBlock_sound (cutoff bound start width : Nat)
    (checked : checkBlock cutoff bound start width = true) :
    ∀ n, start ≤ n → n < start + 2^width → ∃ t ≤ bound, iterate n t < cutoff := by
  induction width generalizing start with
  | zero =>
    intro n hlo hhi
    have eq : n = start := by simp at hhi; omega
    exact eq ▸ (dropsWithin_iff cutoff start bound).mp checked
  | succ width ih =>
    intro n hlo hhi
    simp only [checkBlock, Bool.and_eq_true] at checked
    obtain ⟨left, right⟩ := checked
    by_cases mid : n < start + 2^width
    · exact ih start left n hlo mid
    · rw [Nat.pow_succ] at hhi
      exact ih (start + 2^width) right n (by omega) (by omega)

/-- Each entry is (bit width, worst first-drop time, a start attaining it). -/
def observedBounds : List (Nat × Nat × Nat) :=
  [(2, 5, 3), (3, 10, 7), (4, 8, 15), (5, 65, 27), (6, 60, 55),
   (7, 53, 95), (8, 45, 183), (9, 41, 447), (10, 84, 937),
   (11, 84, 1875), (12, 88, 2223), (13, 77, 7279), (14, 107, 13449),
   (15, 92, 27135), (16, 154, 60975)]

def checkBound (row : Nat × Nat × Nat) : Bool :=
  let (k, bound, witness) := row
  let lo := 2^(k-1)
  decide (2 ≤ k ∧ 0 < bound ∧ lo ≤ witness ∧ witness < 2^k) &&
    (checkBlock lo bound lo (k-1) && !dropsWithin lo witness (bound-1))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem observedBounds_checked : observedBounds.all checkBound = true := by
  decide

theorem observedBounds_widths : observedBounds.map Prod.fst = List.range' 2 15 := by
  decide

/-- The table gives both a bound for all starts and a witness for sharpness. -/
theorem observedBound_exact (k bound witness : Nat)
    (row : (k, bound, witness) ∈ observedBounds) :
    (∀ n, 2^(k-1) ≤ n → n < 2^k → ∃ t ≤ bound, iterate n t < 2^(k-1)) ∧
    (2^(k-1) ≤ witness ∧ witness < 2^k ∧
      ∀ t < bound, 2^(k-1) ≤ iterate witness t) := by
  have proof := List.all_eq_true.mp observedBounds_checked _ row
  simp only [checkBound, Bool.and_eq_true, decide_eq_true_eq] at proof
  obtain ⟨⟨hk, hb, hlo, hhi⟩, checked, sharp⟩ := proof
  have width_eq : (2:Nat)^k = 2^(k-1) + 2^(k-1) := by
    conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), Nat.pow_succ]
    omega
  constructor
  · intro n hn htop
    rw [width_eq] at htop
    exact checkBlock_sound _ _ _ _ checked n hn htop
  · refine ⟨hlo, hhi, ?_⟩
    intro t h
    by_cases low : iterate witness t < 2^(k-1)
    · have hit := (dropsWithin_iff (2^(k-1)) witness (bound-1)).mpr
          ⟨t, by omega, low⟩
      simp [hit] at sharp
    · omega

/-- An iterate with sufficiently few odd steps loses a bit. The added one
    keeps the cumulative contribution of the odd steps in the estimate. -/
theorem iterate_additive_bound (n r : Nat) :
    2^r * (iterate n r + 1) ≤ 3^(oddCount n r) * (n + 2^r) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    have upper : 2 * (step n + 2^r) ≤ stepScale n * (n + 2^(r+1)) := by
      rw [Nat.pow_succ]
      have positive : 0 < (2 : Nat)^r := Nat.pow_pos (by decide)
      by_cases he : n % 2 = 0 <;> simp [stepScale, step, he] <;> omega
    calc
      2^(r+1) * (iterate n (r+1) + 1) =
          2 * (2^r * (iterate (step n) r + 1)) := by rw [iterate_succ, Nat.pow_succ]; ac_rfl
      _ ≤ 2 * (3^(oddCount (step n) r) * (step n + 2^r)) :=
          Nat.mul_le_mul_left 2 (ih (step n))
      _ = 3^(oddCount (step n) r) * (2 * (step n + 2^r)) := by ac_rfl
      _ ≤ 3^(oddCount (step n) r) * (stepScale n * (n + 2^(r+1))) :=
          Nat.mul_le_mul_left _ upper
      _ = 3^(oddCount n (r+1)) * (n + 2^(r+1)) := by
          rw [stepScale_eq_pow, oddCount_succ,
            Nat.pow_add 3 (if n % 2 = 0 then 0 else 1) (oddCount (step n) r)]
          ac_rfl

theorem drops_if_few_odd_steps (n r : Nat) (bucketTop : n < 2^(r+1))
    (few : 3^(oddCount n r + 1) ≤ 2^r) : iterate n r < 2^r := by
  have hb : n + 2^r < 3 * (2:Nat)^r := by
    rw [Nat.pow_succ] at bucketTop
    omega
  have upper := Nat.mul_lt_mul_of_pos_left hb
    (Nat.pow_pos (n := oddCount n r) (show 0 < 3 by decide))
  have h := Nat.lt_of_le_of_lt (iterate_additive_bound n r) upper
  have hh : (3:Nat)^(oddCount n r) * (3*2^r) = 2^r * 3^(oddCount n r + 1) := by
    rw [Nat.pow_succ]
    ac_rfl
  rw [hh] at h
  have hsmall := Nat.lt_of_mul_lt_mul_left h
  omega

end CollatzBucketBounds
