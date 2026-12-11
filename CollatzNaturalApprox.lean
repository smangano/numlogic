import CollatzSparseMachine

/-!
# A finite family obtained by truncating one addend of the odd step

Write the odd shortcut as n/2 + (n+1), with integer division. When
the low w bits have no descent certificate of length at most w, keep
only the low w bits of the second addend. There are no other changes.
The result still has a finite affine table and full binary refinement.

All iterates through time w lie below or at the original iterates with
the same parity. Every input at least 2^w descends within w steps.
-/

namespace CollatzNaturalApprox

open CollatzDescent CollatzSparseMachine

def approx (w n : Nat) : Nat :=
  if n % 2 = 0 ∨ safe (n % 2^w) w then step n
  else n/2 + (n+1) % 2^w

theorem even (w n : Nat) (h : n % 2 = 0) : approx w n = n/2 := by
  simp [approx, step, h]

theorem low (w n : Nat) (small : n+1 < 2^w) : approx w n = step n := by
  unfold approx
  split
  · rfl
  · rename_i h
    rw [Nat.mod_eq_of_lt small, step, if_neg (fun e => h (.inl e))]
    omega

theorem positive (w n : Nat) (hw : 2 ≤ w) (hn : 0 < n) : 0 < approx w n := by
  have big : 4 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  by_cases one : n = 1
  · rw [one, low w 1 (by omega)]; decide
  unfold approx step
  split <;> first | omega | split <;> omega

/-- Truncation deletes a whole multiple of 2^w from the ordinary step. -/
theorem gap (w n : Nat) : ∃ d, step n = approx w n + 2^w*d := by
  unfold approx
  split
  · exact ⟨0, by simp⟩
  · rename_i h
    refine ⟨(n+1)/2^w, ?_⟩
    have := Nat.mod_add_div (n+1) (2^w)
    rw [step, if_neg (fun e => h (.inl e))]
    omega

/-- One low bit of the difference can be lost per subsequent step. -/
theorem prefix_gap (w n t : Nat) (ht : t ≤ w+1) :
    ∃ d, iterate n t = run (approx w) n t + 2^(w+1-t)*d := by
  induction t generalizing n with
  | zero => exact ⟨0, by simp [run]⟩
  | succ t ih =>
    obtain ⟨d, eq⟩ := gap w n
    obtain ⟨u, lower⟩ := ih (approx w n) (by omega)
    have shift : step n = approx w n + 2^t*(2^(w-t)*d) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (by omega : t ≤ w), ← eq]
    refine ⟨2*u + 3^oddCount (approx w n) t*d, ?_⟩
    rw [iterate_succ, shift, iterate_add_pow_mul, run, lower,
      show w+1-(t+1) = w-t by omega, show w+1-t = w-t+1 by omega,
      Nat.pow_succ, Nat.mul_add, Nat.add_assoc]
    congr 1
    ac_rfl

theorem prefix_bound (w n t : Nat) (ht : t ≤ w) :
    run (approx w) n t ≤ iterate n t ∧
      run (approx w) n t % 2^(w-t) = iterate n t % 2^(w-t) := by
  obtain ⟨d, shift⟩ := prefix_gap w n t (by omega)
  rw [shift, show w+1-t = w-t+1 by omega, Nat.pow_succ, Nat.mul_assoc,
    Nat.add_mul_mod_self_left]
  exact ⟨Nat.le_add_right _ _, rfl⟩

theorem prefix_parity (w n t : Nat) (ht : t ≤ w) :
    run (approx w) n t % 2 = iterate n t % 2 := by
  obtain ⟨d, shift⟩ := prefix_gap w n t (by omega)
  rw [shift, show w+1-t = w-t+1 by omega, Nat.pow_succ', Nat.mul_assoc,
    Nat.add_mul_mod_self_left]

theorem descends (w n : Nat) (hw : 2 ≤ w) (large : 2^w ≤ n) :
    ∃ t, t ≤ w ∧ run (approx w) n t < n := by
  by_cases ev : n%2 = 0
  · refine ⟨1, by omega, ?_⟩
    change approx w n < n
    rw [even _ _ ev]
    have := Nat.two_pow_pos w
    omega
  by_cases cert : safe (n%2^w) w
  · obtain ⟨t, early, drop⟩ := (safe_iff _ _).mp cert
    have split : n = n%2^w + 2^t*(2^(w-t)*(n/2^w)) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le early]
      exact (Nat.mod_add_div n (2^w)).symm
    have lift := contraction_lifts (n%2^w) t 1 (by simpa using drop) (2^(w-t)*(n/2^w))
    rw [← split, Nat.one_mul] at lift
    exact ⟨t, early, Nat.lt_of_le_of_lt (prefix_bound w n t early).1 lift⟩
  · refine ⟨1, by omega, ?_⟩
    change approx w n < n
    rw [approx, if_neg (by simp [ev, cert])]
    have below := Nat.mod_lt (n+1) (Nat.two_pow_pos w)
    have small : (n+1)%2^w ≤ n+1-2^w := by
      rw [Nat.mod_eq_sub_mod (by omega : 2^w ≤ n+1)]
      exact Nat.mod_le _ _
    omega

theorem run_pos (w n t : Nat) (hw : 2 ≤ w) (hn : 0 < n) :
    0 < run (approx w) n t := by
  induction t generalizing n with
  | zero => exact hn
  | succ t ih => exact ih _ (positive _ _ hw hn)

theorem total_iff (w : Nat) (hw : 2 ≤ w) :
    Total (approx w) ↔ ∀ n, 0 < n → n < 2^w → Hits (approx w) n 1 := by
  refine ⟨fun all n hn _ => all n hn, fun core n hn => ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 2^w
    · exact core n hn small
    obtain ⟨t, _, drop⟩ := descends w n hw (by omega)
    obtain ⟨u, hit⟩ := ih _ drop (run_pos _ _ _ hw hn)
    exact ⟨t+u, by rw [run_add, hit]⟩

theorem changed_row (m n : Nat) (changed : approx (5*m) n ≠ step n) :
    n % size m ∈ exceptions m := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)), ?_⟩
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro cert
  exact changed (if_pos (Or.inr cert))

theorem arbitrarily_close (K : Nat) :
    ∃ m, 0 < m ∧ K * (exceptions m).length < size m ∧
      ∀ n, approx (5*m) n ≠ step n → n % size m ∈ exceptions m := by
  obtain ⟨m, pos, frac⟩ := CollatzSparseMachine.arbitrarily_close K
  exact ⟨m, pos, frac, changed_row m⟩

/-- Every row has numerator slope either one or three. -/
theorem row (w n q : Nat) (hw : 2 ≤ w) :
    approx w (n+2^w*q) = approx w n +
      (if n % 2 = 0 ∨ safe (n % 2^w) w then stepScale n else 1) * (2^(w-1)*q) := by
  have p : 2^w*q = 2*(2^(w-1)*q) := by
    rw [← Nat.mul_assoc, ← Nat.pow_succ', show (w-1).succ = w by omega]
  have parity : (n+2^w*q)%2 = n%2 := by rw [p, Nat.add_mul_mod_self_left]
  unfold approx
  rw [parity, Nat.add_mul_mod_self_left]
  split
  · rw [p, step_add_two_mul]
  · rw [Nat.add_right_comm n (2^w*q), Nat.add_mul_mod_self_left, p]
    omega

theorem table (w : Nat) (hw : 2 ≤ w) : Table (approx w) (2^w) := by
  refine ⟨Nat.two_pow_pos _, fun n _ => ⟨approx w n,
    (if n % 2 = 0 ∨ safe (n % 2^w) w then stepScale n else 1) * 2^(w-1), fun q => ?_⟩⟩
  rw [row w n q hw, Nat.mul_assoc]

private theorem odd_shift (n k q c : Nat) (hc : c = 1 ∨ c = 3) :
    (n + c*(2^k*q)) % 2^(k+1) = (n + 2^k*q) % 2^(k+1) := by
  rcases hc with rfl | rfl
  · rw [Nat.one_mul]
  · have eq : n + 3*(2^k*q) = n + 2^k*q + 2^(k+1)*q := by
      rw [Nat.pow_succ', Nat.mul_assoc 2]
      omega
    rw [eq, Nat.add_mul_mod_self_left]

theorem shift (w n k q : Nat) (hw : 2 ≤ w) :
    approx w (n+2^(k+1)*q) % 2^(k+1) = (approx w n + 2^k*q) % 2^(k+1) := by
  by_cases small : k+1 ≤ w
  · have same (x : Nat) : approx w x % 2^(k+1) = step x % 2^(k+1) := by
      obtain ⟨d, eq⟩ := gap w x
      have div := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 small) d
      rw [eq, Nat.add_mod, Nat.mod_eq_zero_of_dvd div, Nat.add_zero (approx w x % 2^(k+1)), Nat.mod_mod]
    have original : step (n+2^(k+1)*q) % 2^(k+1) = (step n + 2^k*q) % 2^(k+1) := by
      rw [show 2^(k+1)*q = 2*(2^k*q) by rw [Nat.pow_succ', Nat.mul_assoc], step_add_two_mul]
      apply odd_shift
      unfold stepScale
      split <;> simp
    rw [same, original]
    exact Nat.add_mod_eq_add_mod_right _ (same n).symm
  · have split : 2^(k+1)*q = 2^w*(2^(k+1-w)*q) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (by omega : w ≤ k+1)]
    rw [split, row w _ _ hw, ← Nat.mul_assoc (2^(w-1)), ← Nat.pow_add,
      show w-1+(k+1-w) = k by omega]
    apply odd_shift
    unfold stepScale
    split <;> first | omega | split <;> omega

private theorem reduce (w x k : Nat) (hw : 2 ≤ w) :
    approx w x % 2^(k+1) = approx w (x % 2^(k+2)) % 2^(k+1) := by
  let q := x / 2^(k+2)
  have split : x % 2^(k+2) + 2^(k+1)*(2*q) = x := by
    rw [← Nat.mul_assoc, ← Nat.pow_succ]
    exact Nat.mod_add_div x _
  have eq := shift w (x % 2^(k+2)) k (2*q) hw
  rw [split, ← Nat.mul_assoc (2^k), ← Nat.pow_succ, Nat.add_mul_mod_self_left] at eq
  exact eq

theorem run_shift (w x y k t q : Nat) (hw : 2 ≤ w)
    (same : y % 2^(k+t+1) = (x+2^(k+t)*q) % 2^(k+t+1)) :
    run (approx w) y t % 2^(k+1) =
      (run (approx w) x t + 2^k*q) % 2^(k+1) := by
  induction t generalizing x y with
  | zero => exact same
  | succ t ih =>
    rw [run, run]
    apply ih
    change y % 2^(k+t+2) = (x+2^(k+t+1)*q) % 2^(k+t+2) at same
    rw [reduce w y (k+t) hw, same, ← reduce w _ _ hw, shift w _ _ _ hw]

/-- Adding a bit at any position flips precisely the next parity. -/
theorem flip (w x t : Nat) (hw : 2 ≤ w) :
    run (approx w) (x+2^t) t % 2 = (run (approx w) x t + 1) % 2 := by
  simpa using run_shift w x (x+2^t) 0 t 1 hw (by simp)

theorem preserve (w x t i : Nat) (hw : 2 ≤ w) (lt : i < t) :
    run (approx w) (x+2^t) i % 2 = run (approx w) x i % 2 := by
  have div := Nat.pow_dvd_pow 2 (show 0+i+1 ≤ t by omega)
  have same : (x+2^t) % 2^(0+i+1) = (x+2^(0+i)*0) % 2^(0+i+1) := by
    rw [Nat.mul_zero, Nat.add_zero x, Nat.add_mod, Nat.mod_eq_zero_of_dvd div, Nat.add_zero,
      Nat.mod_mod]
  simpa using run_shift w x (x+2^t) 0 i 0 hw same

private theorem short_bound (w n t : Nat)
    (start : 2*(n+1) ≤ 3*2^w) (short : t < w) : run (approx w) n t < 3^w := by
  have scale : 3^(t+1) * 2^w ≤ 2^(t+1) * 3^w := by
    have split : w = t+1+(w-(t+1)) := by omega
    calc
      _ = 2^(t+1) * (3^(t+1) * 2^(w-(t+1))) := by
        rw [Nat.mul_left_comm, ← Nat.pow_add, ← split]
      _ ≤ 2^(t+1) * (3^(t+1) * 3^(w-(t+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
      _ = _ := by rw [← Nat.pow_add, ← split]
  have bound : 2^(t+1)*(iterate n t+1) ≤ 2^(t+1) * 3^w := calc
    _ = 2*(2^t*(iterate n t+1)) := by rw [Nat.pow_succ', Nat.mul_assoc]
    _ ≤ 2*(3^t*(n+1)) :=
      Nat.mul_le_mul_left _ (CollatzMersenneObstacle.shifted_iterate_bound _ _)
    _ = 3^t*(2*(n+1)) := by ac_rfl
    _ ≤ 3^t*(3*2^w) := Nat.mul_le_mul_left _ start
    _ = 3^(t+1)*2^w := by rw [Nat.pow_succ, Nat.mul_assoc]
    _ ≤ _ := scale
  have le := Nat.le_of_mul_le_mul_left bound (Nat.two_pow_pos _)
  exact Nat.lt_of_le_of_lt (prefix_bound w n t (by omega)).1 le

/-- Starting below 2^w, all subsequent values stay below 3^w, including
excursions above the input width. The stronger starting condition includes
the first value after leaving the core. -/
theorem orbit_bound (w n t : Nat) (hw : 2 ≤ w) (start : 2*(n+1) ≤ 3*2^w) :
    run (approx w) n t < 3^w := by
  induction t using Nat.strongRecOn generalizing n with
  | ind t ih =>
    by_cases short : t < w
    · exact short_bound w n t start short
    by_cases high : 2^w ≤ n
    · obtain ⟨j, early, drop⟩ := descends w n hw high
      have pos : j ≠ 0 := by intro z; rw [z, run] at drop; omega
      rw [show t = j+(t-j) by omega, run_add]
      exact ih _ (by omega) _ (by omega)
    · have next : 2*(approx w n+1) ≤ 3*2^w := by
        obtain ⟨d, eq⟩ := gap w n
        unfold step at eq
        split at eq <;> omega
      rw [show t = (t-1)+1 by omega, run]
      exact ih _ (by omega) _ next

/-- Erase the first state from the cover. If it occurs again before the
hit, erase the intervening lap instead. -/
private theorem short_hit (f : Nat → Nat) (n t : Nat) (cover : List Nat)
    (inside : ∀ i < t, run f n i ∈ cover) (hit : run f n t = 1) :
    ∃ u ≤ cover.length, run f n u = 1 := by
  induction t using Nat.strongRecOn generalizing n cover with
  | ind t ih =>
    cases t with
    | zero => exact ⟨0, Nat.zero_le _, hit⟩
    | succ t =>
      by_cases again : ∃ i < t, run f (f n) i = n
      · obtain ⟨i, lt, back⟩ := again
        rw [run, show t = i+(t-i) by omega, run_add, back] at hit
        exact ih (t-i) (by omega) n cover (fun k hk => inside k (by omega)) hit
      · have tail : ∀ i < t, run f (f n) i ∈ cover.erase n := by
          intro i lt
          have ne : run f (f n) i ≠ n := fun eq => again ⟨i, lt, eq⟩
          exact (List.mem_erase_of_ne ne).mpr (inside (i+1) (by omega))
        obtain ⟨u, le, done⟩ := ih t (by omega) (f n) _ tail hit
        have mem : n ∈ cover := inside 0 (by omega)
        have := List.length_pos_of_mem mem
        rw [List.length_erase_of_mem mem] at le
        exact ⟨u+1, by omega, done⟩

theorem bounded_iff (w : Nat) (hw : 2 ≤ w) :
    Total (approx w) ↔
      ∀ n, 0 < n → n < 2^w → ∃ t ≤ 3^w, run (approx w) n t = 1 := by
  rw [total_iff w hw]
  constructor
  · intro all n pos small
    obtain ⟨t, hit⟩ := all n pos small
    have inside (i : Nat) (_ : i < t) : run (approx w) n i ∈ List.range (3^w) :=
      List.mem_range.mpr (orbit_bound w n i hw (by omega))
    simpa only [List.length_range] using short_hit _ _ _ _ inside hit
  · intro core n pos small
    obtain ⟨t, _, hit⟩ := core n pos small
    exact ⟨t, hit⟩

/-- An executable finite decision procedure. This deliberately simple
specification trades speed for a direct connection to the bound. -/
def check (w : Nat) : Bool :=
  (List.range (2^w)).all fun n =>
    n == 0 || (List.range (3^w+1)).any fun t => run (approx w) n t == 1

theorem check_iff (w : Nat) (hw : 2 ≤ w) : check w = true ↔ Total (approx w) := by
  rw [bounded_iff w hw]
  simp only [check, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true, Nat.lt_succ_iff]
  constructor
  · intro all n pos small
    exact (all n small).resolve_left (by omega)
  · intro all n small
    by_cases zero : n = 0
    · exact .inl zero
    · exact .inr (all n (by omega) small)

/-! ## An infinite progression of genuine five-cycles

The residue at the only truncated edge satisfies 49a+73 = 5·2^w.
Low bits of the rational number -73/49 follow a five-step pattern.
The proof below works solely with natural numbers.
-/

private theorem five_block (a : Nat) (low : a % 32 = 7) :
    32 * iterate a 5 = 81*a+73 := by
  have split : a = 7 + 2^5*(a/32) := by omega
  conv => lhs; rw [split, iterate_add_pow_mul]
  rw [show iterate 7 5 = 20 by decide, show (3:Nat)^oddCount 7 5 = 81 by decide]
  omega

/-- Every prefix through the prescribed precision is noncontracting. -/
theorem survives (a t : Nat) (div : 2^t ∣ 49*a+73) : a ≤ iterate a t := by
  induction t using Nat.strongRecOn generalizing a with
  | ind t ih =>
    obtain ⟨d, eq⟩ := div
    by_cases short : t < 5
    · have base : a = 7%2^t + 2^t*(a/2^t) ∧
          7%2^t ≤ iterate (7%2^t) t ∧ 2^t ≤ 3^oddCount (7%2^t) t := by
        rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with
          rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by decide⟩
      conv => rhs; rw [base.1, iterate_add_pow_mul]
      exact Nat.le_trans (Nat.le_of_eq base.1)
        (Nat.add_le_add base.2.1 (Nat.mul_le_mul_right _ base.2.2))
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 5 ≤ t)
      rw [Nat.pow_add, Nat.mul_assoc] at eq
      have block := five_block a (by omega)
      have next : 2^u ∣ 49*iterate a 5+73 := by
        refine ⟨81*d, ?_⟩
        rw [Nat.mul_left_comm (2^u)]
        omega
      rw [CollatzRunDescent.iterate_add_steps]
      exact Nat.le_trans (by omega : a ≤ iterate a 5) (ih u (by omega) _ next)

theorem progression (k : Nat) : ∃ b, 2^(21*k+10) = 49*b+44 := by
  induction k with
  | zero => exact ⟨20, by decide⟩
  | succ k ih =>
    obtain ⟨b, eq⟩ := ih
    rw [show 21*(k+1)+10 = 21*k+10+21 by omega, Nat.pow_add, eq]
    exact ⟨2097152*b+1883156, by omega⟩

theorem five_cycle (w b : Nat) (eq : 2^w = 49*b+44) :
    run (approx w) (32*b+27) 5 = 32*b+27 := by
  have first : approx w (32*b+27) = 48*b+41 := by
    rw [low _ _ (by omega), step]; split <;> omega
  have second : approx w (48*b+41) = 72*b+62 := by
    rw [low _ _ (by omega), step]; split <;> omega
  have third : approx w (72*b+62) = 36*b+31 := by
    rw [even _ _ (by omega)]; omega
  have fourth : approx w (36*b+31) = 54*b+47 := by
    rw [low _ _ (by omega), step]; split <;> omega
  have residue : (54*b+47)%2^w = 5*b+3 := by
    rw [show 54*b+47 = 5*b+3+2^w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have noCert : ¬safe ((54*b+47)%2^w) w := by
    rw [residue, safe_iff]
    rintro ⟨t, le, drop⟩
    have div : 2^w ∣ 49*(5*b+3)+73 := ⟨5, by omega⟩
    exact Nat.not_lt_of_ge (survives _ _ (Nat.dvd_trans (Nat.pow_dvd_pow 2 le) div)) drop
  have fifth : approx w (54*b+47) = 32*b+27 := by
    rw [approx, if_neg (by simp [noCert, show (54*b+47)%2 ≠ 0 by omega])]
    rw [show 54*b+47+1 = 5*b+4+2^w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [run, first, run, second, run, third, run, fourth, run, fifth, run]

/-- Every width 10 modulo 21 fails universal convergence. At width 10
the cycle is 667 → 1001 → 1502 → 751 → 1127 → 667. -/
theorem infinitely_many_failures (k : Nat) : ¬Total (approx (21*k+10)) := by
  let w := 21*k+10
  obtain ⟨b, eq⟩ := progression k
  change 2^w = 49*b+44 at eq
  intro all
  obtain ⟨t, hit⟩ := all (32*b+27) (by omega)
  change run (approx w) (32*b+27) t = 1 at hit
  have impossible : run (approx w) 1 5 = 1 := by
    calc
      _ = run (approx w) (32*b+27) (t+5) := by rw [run_add, hit]
      _ = 1 := by rw [Nat.add_comm t 5, run_add, five_cycle _ _ eq, hit]
  have one : approx w 1 = 2 := by rw [low _ _ (by omega)]; rfl
  have two : approx w 2 = 1 := by rw [even _ _ (by decide)]
  rw [run, one, run, two, run, one, run, two, run, one, run] at impossible
  contradiction

/-- The entire ordinary trajectory, including magnitudes, is copied as
long as the starting width and the number of steps fit together. -/
theorem exact_run (w l n t : Nat) (fits : n < 2^l) (time : l+t ≤ w) :
    run (approx w) n t = iterate n t := by
  induction t generalizing n l with
  | zero => rfl
  | succ t ih =>
    have more : 2^l < 2^w := Nat.pow_lt_pow_right (by decide) (by omega)
    have next : step n < 2^(l+1) := by
      rw [Nat.pow_succ]
      unfold step
      split <;> omega
    rw [run, low w n (by omega), iterate_succ]
    exact ih _ _ next (by omega)

/-- Arbitrarily high density, arbitrarily many initial input bits and
arbitrarily long exact orbit prefixes can hold at the same time as an
explicit nontrivial cycle. The approximant itself has no dependence on
the requested tolerance, starting width or time. -/
theorem close_failures (K l t : Nat) :
    ∃ m, 2 ≤ 5*m ∧ K * (exceptions m).length < size m ∧
      (∀ n, approx (5*m) n ≠ step n → n % size m ∈ exceptions m) ∧
      (∀ n < 2^l, ∀ i ≤ t, run (approx (5*m)) n i = iterate n i) ∧
      ¬Total (approx (5*m)) := by
  obtain ⟨r, overtakes⟩ := CollatzWidthGrowth.larger_power_overtakes 29 32 (2*K)
    (by decide) (by decide)
  let m := 21*(r+l+t)+2
  have high : l+t ≤ 5*m := by unfold m; omega
  have scale : 2*K * 29^m < 32^m := by
    obtain ⟨d, eq⟩ := Nat.exists_eq_add_of_le (by unfold m; omega : r ≤ m)
    rw [eq, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right overtakes (Nat.pow_pos (by decide)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
  refine ⟨m, by unfold m; omega, ?_, changed_row m, ?_, ?_⟩
  · have few : (exceptions m).length ≤ 2 * 29^m := by
      have := exceptions_bound m
      have := Nat.pow_le_pow_left (by decide : 27 ≤ 29) m
      omega
    calc
      _ ≤ K * (2 * 29^m) := Nat.mul_le_mul_left _ few
      _ = 2*K * 29^m := by ac_rfl
      _ < 32^m := scale
      _ = _ := by unfold size; rw [Nat.pow_mul]
  · exact fun n fits i hi => exact_run _ _ _ _ fits (by omega)
  · rw [show 5*m = 21*(5*(r+l+t))+10 by unfold m; omega]
    exact infinitely_many_failures _

end CollatzNaturalApprox
