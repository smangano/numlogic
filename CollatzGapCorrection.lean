import Std

/-!
# Uniform control of the additive terms along a sparse path

The visit bound below concerns one actual finite path. Clearing the
denominators of a reciprocal sum keeps the entire argument in `Nat`.
For a bound of 2·A^m visits below B^m, the cost of successive shells
decreases in a geometric series of ratio A/B.
-/

namespace CollatzGapCorrection

private theorem sum_split (ts : List Nat) (p : Nat → Bool) (u : Nat → Nat) :
    (ts.map u).sum =
      ((ts.filter p).map u).sum + ((ts.filter (fun i => !p i)).map u).sum := by
  induction ts with
  | nil => rfl
  | cons i ts ih =>
    cases h : p i <;> simp [h, ih, Nat.add_assoc, Nat.add_left_comm]

private theorem shell (ts : List Nat) (u : Nat → Nat) (A Z : Nat)
    (bound : ∀ i ∈ ts, A * u i ≤ Z) :
    A * (ts.map u).sum ≤ ts.length * Z := by
  induction ts with
  | nil => simp
  | cons i ts ih =>
    rw [List.map_cons, List.sum_cons, Nat.mul_add, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun j hj => bound j (by simp [hj]))) (bound i (by simp))

private theorem finite_ceiling (ts : List Nat) (y : Nat → Nat) (B : Nat) (big : 1 < B) :
    ∃ K : Nat, ∀ i ∈ ts, y i < B^K := by
  induction ts with
  | nil => exact ⟨0, by simp⟩
  | cons i ts ih =>
    obtain ⟨K, hk⟩ := ih
    refine ⟨K + y i, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_pow_self big)
    · exact Nat.lt_of_lt_of_le (hk j h) (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))

/-- If u_i ≤ Z/y_i and there are at most 2·A^m visits below B^m,
then summing over visits at or above B^L costs at most C·(A/B)^L·Z. -/
theorem reciprocal (A B C : Nat) (big : 1 < B)
    (budget : 2*A*B + C*A ≤ C*B)
    (y u : Nat → Nat) (n Z L : Nat) (ts : List Nat)
    (nd : ts.Nodup)
    (good : ∀ i ∈ ts, i ≤ n ∧ B^L ≤ y i ∧ y i * u i ≤ Z)
    (cover : ∀ (m : Nat) (xs : List Nat), xs.Nodup →
      (∀ i ∈ xs, i ≤ n ∧ y i < B^m) → xs.length ≤ 2 * A^m) :
    B^L * (ts.map u).sum ≤ C * (A^L * Z) := by
  obtain ⟨k, hk⟩ := finite_ceiling ts y B big
  have top : ∀ i ∈ ts, y i < B^(L+k) := fun i hi =>
    Nat.lt_of_lt_of_le (hk i hi) (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
  clear hk
  induction k generalizing L ts with
  | zero =>
    cases ts with
    | nil => simp
    | cons i ts =>
      exact False.elim (Nat.not_lt_of_ge (good i (by simp)).2.1 (top i (by simp)))
  | succ k ih =>
    let small (i : Nat) : Bool := decide (y i < B^(L+1))
    let lo := ts.filter small
    let hi := ts.filter (fun i => !small i)
    have low (i : Nat) (h : i ∈ lo) : i ∈ ts ∧ y i < B^(L+1) := by
      simpa [lo, small] using h
    have high (i : Nat) (h : i ∈ hi) : i ∈ ts ∧ B^(L+1) ≤ y i := by
      simpa [hi, small] using h
    have count : lo.length ≤ 2 * A^(L+1) :=
      cover _ _ (nd.sublist List.filter_sublist) (fun i h =>
        ⟨(good i (low i h).1).1, (low i h).2⟩)
    have first : B^L * (lo.map u).sum ≤ 2 * A^(L+1) * Z := by
      apply Nat.le_trans (shell lo u (B^L) Z ?_) (Nat.mul_le_mul_right Z count)
      intro i h
      have g := good i (low i h).1
      exact Nat.le_trans (Nat.mul_le_mul_right _ g.2.1) g.2.2
    have rest : B^(L+1) * (hi.map u).sum ≤ C * (A^(L+1) * Z) := by
      apply ih (L+1) hi (nd.sublist List.filter_sublist)
      · intro i h
        have g := good i (high i h).1
        exact ⟨g.1, (high i h).2, g.2.2⟩
      · intro i h
        rw [show L+1+k = L+(k+1) by omega]
        exact top i (high i h).1
    rw [sum_split ts small u, Nat.mul_add]
    change B^L * (lo.map u).sum + B^L * (hi.map u).sum ≤ _
    apply Nat.le_of_mul_le_mul_left _ (show 0 < B by omega)
    rw [Nat.mul_add]
    calc
      _ ≤ B * (2 * A^(L+1) * Z) + C * (A^(L+1) * Z) := by
        apply Nat.add_le_add (Nat.mul_le_mul_left B first)
        rw [← Nat.mul_assoc, ← Nat.pow_succ']
        exact rest
      _ = (2*A*B + C*A) * (A^L * Z) := by
        rw [Nat.add_mul, Nat.pow_succ']
        ac_rfl
      _ ≤ (C*B) * (A^L * Z) := Nat.mul_le_mul_right _ budget
      _ = _ := by ac_rfl

private theorem peak (p : Nat → Nat) (n : Nat) :
    ∃ k ≤ n, ∀ j ≤ n, p j ≤ p k := by
  induction n with
  | zero =>
    refine ⟨0, Nat.le_refl _, fun j h => ?_⟩
    rw [show j = 0 by omega]
    exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨k,hk,hp⟩ := ih
    by_cases h : p k ≤ p (n+1)
    · refine ⟨n+1, Nat.le_refl _, fun j hj => ?_⟩
      by_cases eq : j = n+1
      · rw [eq]; exact Nat.le_refl _
      exact Nat.le_trans (hp j (by omega)) h
    · refine ⟨k, by omega, fun j hj => ?_⟩
      by_cases eq : j = n+1
      · rw [eq]; omega
      exact hp j (by omega)

/-- Scale away the low steps. The entire high part, even if split
into separate excursions, costs at most a factor of two. -/
private theorem correction_scaled (A B C L : Nat) (big : 1 < B)
    (budget : 2*A*B + C*A ≤ C*B)
    (small : 10 * (C * A^L) ≤ 3 * B^L)
    (y d : Nat → Nat) (n : Nat) (d0 : d 0 = 1)
    (rel : ∀ i < n, 3 * (d i * y i) ≤ d (i+1) * y (i+1) ∧
      d (i+1) * y (i+1) ≤ 3 * (d i * y i) + 5 * d i)
    (cover : ∀ (m : Nat) (ts : List Nat), ts.Nodup →
      (∀ i ∈ ts, i ≤ n ∧ y i < B^m) → ts.length ≤ 2 * A^m)
    (scale : Nat → Nat)
    (adjust : ∀ i < n, if y i < B^L then scale (i+1) * (y i + 2) ≤ scale i * y i
      else scale (i+1) = scale i) :
    scale n * (d n * y n) ≤ 2 * (scale 0 * (3^n * y 0)) := by
  let low (i : Nat) := decide (y i < B^L)
  let u (i : Nat) := 3^(n-i) * d i
  let w (i : Nat) := scale i * u i
  let p (i : Nat) := y i * w i
  have clock (i : Nat) (h : i < n) :
      3 * (y (i+1) * u (i+1)) ≤ 3 * (y i * u i) + 5 * u i := by
    have b := Nat.mul_le_mul_left (3^(n-i)) (rel i h).2
    rw [Nat.mul_add] at b
    have split : 3^(n-i) = 3 * 3^(n-(i+1)) := by
      rw [show n-i = (n-(i+1))+1 by omega, Nat.pow_succ']
    unfold u
    rw [split] at b ⊢
    simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using b
  have pay_step (i : Nat) (h : i < n) :
      3 * p (i+1) ≤ 3 * p i + 5 * (if low i then 0 else w i) := by
    have b := clock i h
    have change := adjust i h
    by_cases hl : low i = true
    · rw [if_pos (of_decide_eq_true hl)] at change
      have lhs : y (i+1) * u (i+1) ≤ (y i + 2) * u i := by rw [Nat.add_mul]; omega
      rw [if_pos hl, Nat.mul_zero, Nat.add_zero]
      apply Nat.mul_le_mul_left
      unfold p w
      calc
        _ = scale (i+1) * (y (i+1) * u (i+1)) := by ac_rfl
        _ ≤ scale (i+1) * ((y i + 2) * u i) := Nat.mul_le_mul_left _ lhs
        _ ≤ scale i * y i * u i := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ change
        _ = _ := by ac_rfl
    · rw [if_neg (fun h => hl (decide_eq_true h))] at change
      rw [if_neg hl]
      unfold p w
      rw [change]
      have b' := Nat.mul_le_mul_left (scale i) b
      rw [Nat.mul_add] at b'
      simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using b'
  let highs (k : Nat) := (List.range k).filter (fun i => !(low i))
  have tel (k : Nat) (hk : k ≤ n) :
      3 * p k ≤ 3 * p 0 + 5 * ((highs k).map w).sum := by
    induction k with
    | zero => simp [highs]
    | succ k ih =>
      have prev := ih (by omega)
      have step := pay_step k (by omega)
      unfold highs at prev ⊢
      rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
      cases h : low k <;> simp [h] at step ⊢ <;> omega
  obtain ⟨j,hj,bound⟩ := peak p n
  have mass := reciprocal A B C big budget y w n (p j) L (highs j)
    (List.nodup_range.sublist List.filter_sublist)
    (fun i hi => by
      have mem : i < j ∧ B^L ≤ y i := by simpa [highs, low] using hi
      exact ⟨by omega, mem.2, bound i (by omega)⟩) cover
  have endval : p n ≤ 2 * p 0 := by
    have upper := bound n (Nat.le_refl _)
    have := tel j hj
    have pay : 10 * ((highs j).map w).sum ≤ 3 * p j := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < B^L by exact Nat.pow_pos (by omega))
      calc
        _ = 10 * (B^L * ((highs j).map w).sum) := by ac_rfl
        _ ≤ 10 * (C * (A^L * p j)) := Nat.mul_le_mul_left _ mass
        _ = 10 * (C * A^L) * p j := by ac_rfl
        _ ≤ 3 * B^L * p j := Nat.mul_le_mul_right _ small
        _ = _ := by ac_rfl
    omega
  simpa [p, w, u, d0, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using endval

/-- Uniform distortion for all positive paths satisfying the visit bound.
The constant depends on the cover alone, independent of the horizon. -/
theorem correction_positive (A B C L : Nat) (big : 1 < B)
    (budget : 2*A*B + C*A ≤ C*B)
    (small : 10 * (C * A^L) ≤ 3 * B^L)
    (y d : Nat → Nat) (n : Nat) (d0 : d 0 = 1)
    (rel : ∀ i < n, 3 * (d i * y i) ≤ d (i+1) * y (i+1) ∧
      d (i+1) * y (i+1) ≤ 3 * (d i * y i) + 5 * d i)
    (pos : ∀ i ≤ n, 0 < y i)
    (cover : ∀ (m : Nat) (ts : List Nat), ts.Nodup →
      (∀ i ∈ ts, i ≤ n ∧ y i < B^m) → ts.length ≤ 2 * A^m) :
    d n * y n ≤ (2 * 3^(2*A^L)) * (3^n * y 0) := by
  let low (i : Nat) := decide (y i < B^L)
  let count (i : Nat) := ((List.range i).filter low).length
  let scale (i : Nat) := 3^(count n - count i)
  have bound := correction_scaled A B C L big budget small y d n d0 rel cover scale (by
    intro i h
    split
    · next hi =>
        have cnt : count (i+1) = count i + 1 := by simp [count, List.range_succ, low, hi]
        have hn : count (i+1) ≤ count n :=
          ((List.range_sublist.mpr (show i+1 ≤ n by omega)).filter low).length_le
        have adjust : scale i = 3 * scale (i+1) := by
          unfold scale
          rw [show count n - count i = (count n - count (i+1))+1 by omega, Nat.pow_succ']
        rw [adjust, Nat.mul_comm 3, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by have := pos i (by omega); omega)
    · next hi =>
        have cnt : count (i+1) = count i := by simp [count, List.range_succ, low, hi]
        unfold scale
        rw [cnt])
  have first : scale 0 = 3^(count n) := by simp [scale, count]
  have last : scale n = 1 := by simp [scale]
  rw [last, Nat.one_mul, first, ← Nat.mul_assoc] at bound
  apply Nat.le_trans bound
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  apply cover L _ (List.nodup_range.sublist List.filter_sublist)
  intro i hi
  have h : i < n ∧ y i < B^L := by simpa [low] using hi
  exact ⟨Nat.le_of_lt h.1, h.2⟩

private def factors (a : Nat) : List Nat → Nat
  | [] => 1
  | x :: xs => (x + a) * factors a xs

private theorem factors_append (a : Nat) (xs ys : List Nat) :
    factors a (xs ++ ys) = factors a xs * factors a ys := by
  induction xs with
  | nil => simp [factors]
  | cons x xs ih => simp [factors, ih, Nat.mul_assoc]

private theorem factors_pos (xs : List Nat) (pos : ∀ x ∈ xs, 0 < x) :
    0 < factors 0 xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    exact Nat.mul_pos (pos x (by simp)) (ih (fun y h => pos y (by simp [h])))

/-- Insert the missing odd factors to telescope the product of (x+2)/x. -/
private theorem odd_product (a b : Nat) (xs : List Nat) (nd : xs.Nodup)
    (ok : ∀ x ∈ xs, a ≤ x ∧ x < b ∧ x%2 = 1) :
    a * factors 2 xs ≤ max a (b+1) * factors 0 xs := by
  induction b using Nat.strongRecOn generalizing xs with
  | ind b ih =>
    cases b with
    | zero =>
      cases xs with
      | nil => simpa [factors] using Nat.le_max_left a 1
      | cons x xs => exact False.elim (Nat.not_lt_zero x (ok x (by simp)).2.1)
    | succ k =>
      by_cases h : k ∈ xs
      · have hk := ok k h
        obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp h
        have reduced : (s++t).Nodup := by
          obtain ⟨hs,ht,dis⟩ := List.nodup_append.mp nd
          exact List.nodup_append.mpr ⟨hs,(List.nodup_cons.mp ht).2,
            fun x hx y hy => dis x hx y (by simp [hy])⟩
        have lower : ∀ x ∈ s++t, a ≤ x ∧ x < k-1 ∧ x%2 = 1 := by
          intro x hx
          obtain ⟨_,ht,dis⟩ := List.nodup_append.mp nd
          have ne : x ≠ k := by
            rcases List.mem_append.mp hx with l | r
            · exact dis x l k (by simp)
            · exact fun eq => (List.nodup_cons.mp ht).1 (eq ▸ r)
          have := ok x (by simp at hx ⊢; grind)
          omega
        have step := ih (k-1) (by omega) (s++t) reduced lower
        rw [show max a (k-1+1) = k by omega] at step
        rw [show max a (k.succ+1) = k+2 by omega]
        calc
          _ = (k+2) * (a * factors 2 (s++t)) := by
            rw [factors_append, factors, factors_append]
            ac_rfl
          _ ≤ (k+2) * (k * factors 0 (s++t)) := Nat.mul_le_mul_left _ step
          _ = _ := by
            rw [factors_append, factors_append, factors, Nat.add_zero]
            ac_rfl
      · have lower : ∀ x ∈ xs, a ≤ x ∧ x < k ∧ x%2 = 1 := by
          intro x hx
          have := ok x hx
          have ne : x ≠ k := fun eq => h (eq ▸ hx)
          omega
        exact Nat.le_trans (ih k (by omega) xs nd lower) (Nat.mul_le_mul_right _ (by omega))

/-- A sharper absolute cutoff for distinct odd states above the seed.
The low factors telescope, so the estimate does not require a large seed. -/
theorem correction_odd (A B C L : Nat) (big : 1 < B)
    (budget : 2*A*B + C*A ≤ C*B)
    (small : 10 * (C * A^L) ≤ 3 * B^L)
    (y d : Nat → Nat) (n : Nat) (d0 : d 0 = 1)
    (rel : ∀ i < n, 3 * (d i * y i) ≤ d (i+1) * y (i+1) ∧
      d (i+1) * y (i+1) ≤ 3 * (d i * y i) + 5 * d i)
    (pos : ∀ i ≤ n, 0 < y i)
    (cover : ∀ (m : Nat) (ts : List Nat), ts.Nodup →
      (∀ i ∈ ts, i ≤ n ∧ y i < B^m) → ts.length ≤ 2 * A^m)
    (odd : ∀ i ≤ n, y i % 2 = 1)
    (separate : ∀ i ≤ n, ∀ j ≤ n, y i = y j → i = j)
    (high : ∀ i ≤ n, y 0 ≤ y i) :
    d n * y n ≤ 2 * (3^n * max (y 0) (B^L+1)) := by
  let low (i : Nat) := decide (y i < B^L)
  let values (ts : List Nat) := (ts.filter low).map y
  let scale (i : Nat) :=
    factors 0 (values (List.range i)) * factors 2 (values (List.range' i (n-i)))
  have bound := correction_scaled A B C L big budget small y d n d0 rel cover scale (by
    intro i h
    have split : List.range' i (n-i) = i :: List.range' (i+1) (n-(i+1)) := by
      rw [show n-i = n-(i+1)+1 by omega, List.range'_succ]
    unfold scale
    rw [split, List.range_succ]
    by_cases hlow : y i < B^L
    · rw [if_pos hlow]
      simp [values, low, hlow, factors_append, factors, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm]
    · simp [values, low, hlow])
  let xs := values (List.range n)
  have nd : xs.Nodup := by
    apply List.pairwise_map.mpr
    have nd : ((List.range n).filter low).Nodup := List.nodup_range.sublist List.filter_sublist
    apply nd.imp_of_mem
    intro i j hi hj ne eq
    have bi := List.mem_range.mp (List.mem_filter.mp hi).1
    have bj := List.mem_range.mp (List.mem_filter.mp hj).1
    exact ne (separate i (by omega) j (by omega) eq)
  have mem (x : Nat) (h : x ∈ xs) : y 0 ≤ x ∧ x < B^L ∧ x%2 = 1 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have q : i < n ∧ y i < B^L := by simpa [low] using hi
    exact ⟨high i (by omega), q.2, odd i (by omega)⟩
  have positive := factors_pos xs (fun x hx =>
    Nat.lt_of_lt_of_le (pos 0 (Nat.zero_le _)) (mem x hx).1)
  have first : scale 0 = factors 2 xs := by
    simp [scale, xs, ← List.range_eq_range', values, factors]
  have last : scale n = factors 0 xs := by simp [scale, xs, values, factors]
  rw [last, first] at bound
  apply Nat.le_of_mul_le_mul_left _ positive
  calc
    _ ≤ 2 * (factors 2 xs * (3^n * y 0)) := bound
    _ = 2 * 3^n * (y 0 * factors 2 xs) := by ac_rfl
    _ ≤ 2 * 3^n * (max (y 0) (B^L+1) * factors 0 xs) :=
      Nat.mul_le_mul_left _ (odd_product (y 0) (B^L) xs nd mem)
    _ = _ := by ac_rfl

/-- Above the cutoff the pure multiplier is accurate up to a factor of two.
The hypotheses do not require statistical independence of the gaps. -/
theorem correction_of_cover (A B C L : Nat) (big : 1 < B)
    (budget : 2*A*B + C*A ≤ C*B)
    (small : 10 * (C * A^L) ≤ 3 * B^L)
    (y d : Nat → Nat) (n : Nat) (d0 : d 0 = 1)
    (rel : ∀ i < n, 3 * (d i * y i) ≤ d (i+1) * y (i+1) ∧
      d (i+1) * y (i+1) ≤ 3 * (d i * y i) + 5 * d i)
    (high : ∀ i ≤ n, B^L ≤ y i)
    (cover : ∀ (m : Nat) (ts : List Nat), ts.Nodup →
      (∀ i ∈ ts, i ≤ n ∧ y i < B^m) → ts.length ≤ 2 * A^m) :
    d n * y n ≤ 2 * (3^n * y 0) := by
  have bound := correction_scaled A B C L big budget small y d n d0 rel cover (fun _ => 1)
    (fun i hi => by simp [Nat.not_lt.mpr (high i (by omega))])
  simpa using bound

/-- Two possible gaps per trit of the endpoint. -/
theorem correction (y d : Nat → Nat) (n : Nat) (d0 : d 0 = 1)
    (rel : ∀ i < n, 3 * (d i * y i) ≤ d (i+1) * y (i+1) ∧
      d (i+1) * y (i+1) ≤ 3 * (d i * y i) + 5 * d i)
    (high : ∀ i ≤ n, 3^10 ≤ y i)
    (cover : ∀ (m : Nat) (ts : List Nat), ts.Nodup →
      (∀ i ∈ ts, i ≤ n ∧ y i < 3^m) → ts.length ≤ 2 * 2^m) :
    d n * y n ≤ 2 * (3^n * y 0) :=
  correction_of_cover 2 3 12 10 (by decide) (by decide) (by decide) y d n d0 rel high cover

/-- Seven possible words per pair of trits of the endpoint. -/
theorem correction_long (y d : Nat → Nat) (n : Nat) (d0 : d 0 = 1)
    (rel : ∀ i < n, 3 * (d i * y i) ≤ d (i+1) * y (i+1) ∧
      d (i+1) * y (i+1) ≤ 3 * (d i * y i) + 5 * d i)
    (high : ∀ i ≤ n, 9^22 ≤ y i)
    (cover : ∀ (m : Nat) (ts : List Nat), ts.Nodup →
      (∀ i ∈ ts, i ≤ n ∧ y i < 9^m) → ts.length ≤ 2 * 7^m) :
    d n * y n ≤ 2 * (3^n * y 0) :=
  correction_of_cover 7 9 63 22 (by decide) (by decide) (by decide) y d n d0 rel high cover

end CollatzGapCorrection
