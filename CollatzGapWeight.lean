import CollatzTernaryHistory

/-!
# Binary weight of fast gap windows

An odd input carries weight three, an even input weight two. The two
children of every parity prefix together multiply its weight by five.
A trace realizing k complete gaps in w clocks has at least k odd
inputs there, even when the last few clocks fall inside a longer gap.
-/

namespace CollatzGapWeight

open CollatzTernaryHistory CollatzDyadicGuard CollatzTwoUnit

private def weight (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | w+1, x => (2 + run f x w % 2) * weight f w x

private theorem same (f : Nat → Nat) (x y w : Nat)
    (h : ∀ i < w, run f x i % 2 = run f y i % 2) :
    weight f w x = weight f w y := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [weight, weight, h w (by omega), ih (fun i hi => h i (by omega))]

private theorem split (f : Nat → Nat) (flip : Flip f) (x w : Nat) :
    weight f (w+1) x + weight f (w+1) (x+2^w) = 5 * weight f w x := by
  rw [weight, weight, same f _ x w (preserves flip x w), ← Nat.add_mul]
  have h := flip x w
  have c : 2 + run f x w % 2 + (2 + run f (x + 2^w) w % 2) = 5 := by omega
  rw [c]

private theorem pair_sum (f : Nat → Nat) (flip : Flip f) (w : Nat) (xs : List Nat) :
    (xs.map (weight f (w+1))).sum +
      (xs.map (fun x => weight f (w+1) (2^w+x))).sum = 5 * (xs.map (weight f w)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_comm (2^w) x]
    have := split f flip x w
    omega

private theorem total (f : Nat → Nat) (flip : Flip f) (w : Nat) :
    ((List.range (2^w)).map (weight f w)).sum = 5^w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [show 2^(w+1) = 2^w+2^w by rw [Nat.pow_succ, Nat.mul_two],
      List.range_add, List.map_append, List.sum_append, List.map_map]
    change ((List.range (2^w)).map (weight f (w+1))).sum +
      ((List.range (2^w)).map (fun x => weight f (w+1) (2^w+x))).sum = _
    rw [pair_sum f flip, ih, Nat.pow_succ']

private def heavy (f : Nat → Nat) (w k x : Nat) : Bool :=
  decide (3^k * 2^w ≤ weight f w x * 2^k)

private theorem count (f : Nat → Nat) (w k : Nat) (xs : List Nat) :
    (xs.filter (heavy f w k)).length * 3^k * 2^w ≤ (xs.map (weight f w)).sum * 2^k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons, Nat.add_mul]
    split
    · next h =>
        rw [List.length_cons, Nat.succ_mul, Nat.add_mul, Nat.add_comm]
        exact Nat.add_le_add (of_decide_eq_true h) ih
    · exact Nat.le_trans ih (Nat.le_add_left _ _)

private theorem extend (f : Nat → Nat) (x k t w : Nat) (le : t ≤ w)
    (enough : 3^k * 2^t ≤ weight f t x * 2^k) :
    3^k * 2^w ≤ weight f w x * 2^k := by
  induction w with
  | zero => exact (show t = 0 by omega) ▸ enough
  | succ w ih =>
    by_cases eq : t = w+1
    · exact eq ▸ enough
    calc
      _ = 2 * (3^k * 2^w) := by rw [Nat.pow_succ 2 w]; ac_rfl
      _ ≤ 2 * (weight f w x * 2^k) := Nat.mul_le_mul_left _ (ih (by omega))
      _ ≤ (2 + run f x w % 2) * (weight f w x * 2^k) :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      _ = _ := by rw [weight, Nat.mul_assoc]

private theorem run_add (f : Nat → Nat) (x t u : Nat) :
    run f x (t+u) = run f (run f x t) u := by
  induction t generalizing x with
  | zero => simp [run]
  | succ t ih => rw [Nat.succ_add, run, ih]; rfl

variable {g : Bool} {y a : Nat → Nat} {n : Nat}

private theorem enough (tr : Trace g y a n) (i k w : Nat)
    (endpt : i+k ≤ n) (early : clocks a (i+k) ≤ clocks a i + w) :
    3^k * 2^w ≤ weight (machine g) w (y i) * 2^k := by
  induction k generalizing w with
  | zero => exact extend _ _ _ 0 _ (Nat.zero_le _) (by simp [weight])
  | succ k ih =>
    have mono : clocks a i ≤ clocks a (i+k) := by
      clear ih early
      induction k with
      | zero => exact Nat.le_refl _
      | succ k prev =>
        rw [← Nat.add_assoc, clocks]
        exact Nat.le_trans (prev (by omega)) (Nat.le_add_right _ _)
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le mono
    have before := ih t (by omega) (Nat.le_of_eq ht)
    have odd := tr.realize (i+k) (by omega)
    rw [ht, run_add, tr.realize i (by omega)] at odd
    have h := tr.pos (i+k) (by omega)
    rw [← Nat.add_assoc, clocks] at early
    apply extend _ _ _ (t+1) _ (by omega)
    rw [weight, odd, tr.odd _ (by omega), Nat.pow_succ 3 k, Nat.pow_succ 2 t, Nat.pow_succ 2 k]
    calc
      _ = 6 * (3^k * 2^t) := by rw [show 6 = 3*2 by rfl]; ac_rfl
      _ ≤ 6 * (weight (machine g) t (y i) * 2^k) := Nat.mul_le_mul_left _ before
      _ = _ := by rw [show 6 = 3*2 by rfl, show 2+1 = 3 by rfl]; ac_rfl

/-- Count short forward windows on either actual machine. No assumption on
the gap alphabet is used. -/
theorem fast_bound (tr : Trace g y a n) (diff : Distinct y n) (w k : Nat) (ts : List Nat)
    (nd : ts.Nodup)
    (ok : ∀ i ∈ ts, i+k ≤ n ∧ y i < 2^w ∧ clocks a (i+k) < clocks a i + w) :
    ts.length * 3^k * 2^w ≤ 5^w * 2^k := by
  have flip : Flip (machine g) := by
    cases g
    · exact flip_iff_lift.mpr step_lift
    · exact flip_iff_lift.mpr neighbor_lift
  have sep : (ts.map y).Nodup := by
    apply List.pairwise_map.mpr
    apply nd.imp_of_mem
    intro i j hi hj ne eq
    have := (ok i hi).1
    have := (ok j hj).1
    exact ne (diff i (by omega) j (by omega) eq)
  let xs := List.range (2^w)
  have sub : ts.map y ⊆ xs.filter (heavy (machine g) w k) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    obtain ⟨ends,bound,early⟩ := ok i hi
    exact List.mem_filter.mpr ⟨List.mem_range.mpr bound,
      decide_eq_true (enough tr i k w ends (Nat.le_of_lt early))⟩
  have len := size_of_subset _ _ sep sub
  rw [List.length_map] at len
  have upper := count (machine g) w k xs
  unfold xs at upper
  rw [total _ flip] at upper
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ len)) upper

end CollatzGapWeight
