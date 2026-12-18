import CollatzGapOccupancy

/-!
# A linear minimum-seed bound without assuming distinct states

For either surviving rule, suppose every odd-prefix multiplier is
between 1 and 2. At 36·3^m complete gaps, m ≥ 6, the seed exceeds
3^m. The proof uses ternary histories on the initial part, then
forces a later state above every possible earlier cycle.
-/

namespace CollatzBalancedGaps

open CollatzTernaryHistory CollatzGapLanguage

def Band (U : Nat) (a : Nat → Nat) (n : Nat) : Prop :=
  ∀ i ≤ n, 2^(clocks a i) ≤ 3^i ∧ 3^i ≤ U*2^(clocks a i)

abbrev Balanced := Band 2

variable {g : Bool} {y a : Nat → Nat} {n : Nat}

private theorem short (tr : Trace g y a n) (band : Balanced a n)
    (i : Nat) (lt : i < n) : a i = 1 ∨ a i = 2 := by
  have upper := (band (i+1) lt).1
  rw [clocks, Nat.pow_add, Nat.pow_succ] at upper
  have prev := (band i (by omega)).2
  have cap : 2^(a i) ≤ 6 :=
    Nat.le_of_mul_le_mul_left (c := 2^(clocks a i)) (by omega) (Nat.two_pow_pos _)
  have pos := tr.pos i lt
  by_cases bad : 3 ≤ a i
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    omega
  omega

/-- The normalized state lies between x+i/(3U) and x+5i/3. -/
private theorem normalized {U : Nat} (tr : Trace g y a n) (band : Band U a n)
    (i : Nat) (hi : i ≤ n) :
    (3*U*y 0+i)*3^i ≤ 3*U*(2^(clocks a i)*y i) ∧
    3*(2^(clocks a i)*y i) ≤ (3*y 0+5*i)*3^i := by
  induction i with
  | zero => simp [clocks, Nat.mul_comm]
  | succ i ih =>
    obtain ⟨low,high⟩ := ih (by omega)
    obtain ⟨lo,up⟩ := band i (by omega)
    have link := tr.link i hi
    have off : 1 ≤ offset g (a i) ∧ offset g (a i) ≤ 5 := by
      unfold offset; split <;> omega
    have one := Nat.mul_le_mul_left (U*2^(clocks a i)) off.1
    rw [Nat.mul_one, Nat.mul_assoc] at one
    have five := Nat.mul_le_mul_left (2^(clocks a i)) off.2
    rw [clocks, Nat.pow_add 2, Nat.mul_assoc (2^(clocks a i)), link, Nat.mul_add,
      Nat.mul_left_comm _ 3, Nat.pow_succ 3 i,
      show 3*U*y 0+(i+1) = (3*U*y 0+i)+1 by omega,
      show 3*y 0+5*(i+1) = (3*y 0+5*i)+5 by omega,
      Nat.add_mul (3*U*y 0+i) 1, Nat.add_mul (3*y 0+5*i) 5,
      Nat.one_mul, ← Nat.mul_assoc (3*U*y 0+i), ← Nat.mul_assoc (3*y 0+5*i)]
    rw [Nat.mul_add (3*U), Nat.mul_left_comm _ 3 (2^(clocks a i)*y i),
        Nat.mul_assoc 3 U (2^(clocks a i)*offset g (a i))]
    omega

theorem height {U : Nat} (tr : Trace g y a n) (band : Band U a n) (i : Nat) (hi : i ≤ n) :
    3*U*y 0+i ≤ 3*U*y i ∧ 3*y i ≤ (3*y 0+5*i)*U := by
  obtain ⟨lower,upper⟩ := normalized tr band i hi
  obtain ⟨lo,up⟩ := band i hi
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^i from Nat.pow_pos (by decide))
    apply Nat.le_trans lower
    rw [Nat.mul_assoc (3*U), Nat.mul_comm (y i) (3^i)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ lo)
  · apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (clocks a i))
    rw [Nat.mul_assoc 3, Nat.mul_comm (y i)]
    apply Nat.le_trans upper
    apply Nat.le_trans (Nat.mul_le_mul_left _ up)
    rw [← Nat.mul_assoc]
    exact Nat.le_refl _

private theorem odd_power_unique (r s x z : Nat)
    (ox : x%2 = 1) (oz : z%2 = 1) (eq : 2^r*x = 2^s*z) : x = z := by
  have less {u v w t : Nat} (ow : w%2 = 1) (lt : u < v) (e : 2^u*w = 2^v*t) : False := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show u+1 ≤ v from lt)
    rw [hd, Nat.add_right_comm, Nat.pow_succ, Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc] at e
    have := Nat.mul_left_cancel (Nat.two_pow_pos _) e
    rw [Nat.mul_left_comm] at this
    omega
  rcases Nat.lt_trichotomy r s with lt|rfl|gt
  · exact (less ox lt eq).elim
  · exact Nat.mul_left_cancel (Nat.two_pow_pos _) eq
  · exact (less oz gt eq.symm).elim

private theorem deterministic (tr : Trace g y a n)
    (i j : Nat) (hi : i < n) (hj : j < n) (eq : y i = y j) :
    y (i+1) = y (j+1) := by
  have branch (t : Nat) (ht : t < n) : a t = 1 ↔ y t % 4 = 3 := by
    have e := tr.link t ht
    have o := tr.odd (t+1) ht
    have p := tr.pos t ht
    by_cases small : a t = 1
    · rw [small] at e
      cases g <;> simp [offset] at e <;> omega
    · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a t by omega)
      rw [hr, Nat.pow_add, Nat.mul_assoc, show offset g (2+r) = 1 by simp [offset]; omega] at e
      omega
  have off : offset g (a i) = offset g (a j) := by
    have one := branch i hi
    have two := branch j hj
    unfold offset
    simp only [Bool.and_eq_true, beq_iff_eq]
    simp only [one, two, eq]
  apply odd_power_unique (a i) (a j) _ _ (tr.odd _ hi) (tr.odd _ hj)
  rw [tr.link i hi, tr.link j hj, off, eq]

private theorem before_record (tr : Trace g y a n)
    (k : Nat) (early : k ≤ n) (record : ∀ i ≤ k, y i < y n) :
    Distinct y k := by
  have no (i j : Nat) (lt : i < j) (hj : j ≤ k) (same : y i = y j) : False := by
    have periodic (t : Nat) (ht : t ≤ n) : ∃ u < j, y u = y t := by
      induction t with
      | zero => exact ⟨0, by omega, rfl⟩
      | succ t ih =>
        obtain ⟨u,hu,eq⟩ := ih (by omega)
        -- Keep the representative strictly below j.
        have next := deterministic tr u t (by omega) (by omega) eq
        by_cases hit : u+1 = j
        · rw [hit] at next
          exact ⟨i,lt,same.trans next⟩
        · exact ⟨u+1, by omega, next⟩
    obtain ⟨u,hu,eq⟩ := periodic n (Nat.le_refl _)
    exact Nat.ne_of_lt (record u (by omega)) eq
  intro i hi j hj eq
  rcases Nat.lt_trichotomy i j with lt|rfl|gt
  · exact (no i j lt hj eq).elim
  · rfl
  · exact (no j i gt hi eq.symm).elim

private theorem ratio (m : Nat) (hm : 6 ≤ m) : 2*2^(m+2) ≤ 3^m := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show 6+(r+1)+2 = (6+r+2)+1 by omega, Nat.pow_succ 2 (6+r+2),
      show 6+(r+1) = (6+r)+1 by omega, Nat.pow_succ 3 (6+r)]
    omega

/-- This finite bound does not require a no-repeat hypothesis. -/
theorem linear (tr : Trace g y a n) (band : Balanced a n)
    (m : Nat) (hm : 6 ≤ m) (long : 36 * 3^m ≤ n) : 3^m < y 0 := by
  apply Nat.lt_of_not_ge
  intro small
  let k := 3^m
  have pos : 0 < k := Nat.pow_pos (by decide)
  have low (i : Nat) (hi : i ≤ k) : y i < 6*k := by
    have := (height tr band i (by unfold k at hi; omega)).2
    unfold k at *
    omega
  have high : 6*k ≤ y n := by
    have := (height tr band n (Nat.le_refl _)).1
    unfold k
    omega
  have le : k ≤ n := by unfold k; omega
  have diff := before_record tr k le (fun i hi => Nat.lt_of_lt_of_le (low i hi) high)
  have cut : Trace g y a k := ⟨fun i hi => tr.odd i (by omega),
    fun i hi => tr.pos i (by omega), fun i hi => tr.link i (by omega)⟩
  have count := binary_bound cut diff 1 2 (fun i hi => short tr band i (by omega))
    (m+2) (List.range (k+1)) List.nodup_range (by
      intro i mem
      have hi := Nat.le_of_lt_succ (List.mem_range.mp mem)
      have := low i hi
      refine ⟨hi, ?_⟩
      rw [Nat.pow_add]
      change y i < k*9
      omega)
  rw [List.length_range] at count
  exact Nat.not_succ_le_self k (Nat.le_trans count (ratio m hm))

private theorem scale (n : Nat) (long : 36*3^6 ≤ n) :
    ∃ m ≥ 6, 36*3^m ≤ n ∧ n < 108*3^m := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases start : n+1 = 36*3^6
    · exact ⟨6, by decide, by omega, by omega⟩
    obtain ⟨m, big, lo, hi⟩ := ih (by omega)
    by_cases cross : n+1 = 108*3^m
    · exact ⟨m+1, by omega, by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ]; omega⟩
    exact ⟨m, big, by omega, by omega⟩

/-- All sufficiently long segments with every M_i between 1 and 2.
There is no separate survival, distinctness or initial height hypothesis. -/
theorem linear_all (tr : Trace g y a n) (band : Balanced a n) (long : 26244 ≤ n) :
    n < 108*y 0 := by
  obtain ⟨m, big, lo, hi⟩ := scale n long
  have := linear tr band m big lo
  omega

/-- At U=16^m, there are at most U^24 visits below 4·U^25
on a distinct segment. The grid makes the rounding integral. -/
private theorem sparse_cut (tr : Trace g y a n) (nd : Distinct y n)
    (m : Nat) (hm : 9 ≤ m) (low : ∀ i ≤ n, y i < 4*(16^m)^25) :
    n+1 ≤ (16^m)^24 := by
  let w := 100*m+2
  let k := 63*m-1
  have kg : k+1 = 63*m := by unfold k; omega
  have width : 2^w = 4*(16^m)^25 := by
    change 2^(100*m+2) = 4*((2^4)^m)^25
    rw [Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_mul, show 4*(m*25) = 100*m by omega,
      Nat.mul_comm]
  have room : 12*3^k ≤ 2^w := by
    rw [show 12*3^k = 3^(63*m)*4 by rw [← kg, Nat.pow_succ]; omega]
    unfold w
    rw [Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) m)
  have visits := CollatzGapOccupancy.visits tr nd w k (by unfold w k; omega) room
    (List.range (n+1)) List.nodup_range (fun i hi => by
      have inside := Nat.le_of_lt_succ (List.mem_range.mp hi)
      exact ⟨inside, by rw [width]; exact low i inside⟩)
  rw [List.length_range] at visits
  have exp : 375*(5^100)^m ≤ 8*(3^63*2^133)^m := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.pow_add, Nat.pow_add (3^63*2^133), ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) d)
  apply Nat.le_of_mul_le_mul_right (c := 3^k*2^(w-k)) _
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _))
  apply Nat.le_trans visits
  apply Nat.le_of_mul_le_mul_left (c := 3) _ (by decide)
  have left : 3*(5*5^w) = 375*(5^100)^m := by
    unfold w
    rw [Nat.pow_add, Nat.pow_mul]
    omega
  rw [left]
  apply Nat.le_trans exp
  have e : (16^m)^24 = 2^(96*m) := by
    change ((2^4)^m)^24 = _
    rw [← Nat.pow_mul, ← Nat.pow_mul, show 4*(m*24) = 96*m by omega]
  have combine : 2^(96*m)*2^(w-k) = 8*(2^133)^m := by
    rw [← Nat.pow_add, show 96*m+(w-k) = 3+133*m by unfold w; omega, Nat.pow_add, Nat.pow_mul]
  rw [e, Nat.mul_pow, Nat.mul_left_comm 3 (2^(96*m)), ← Nat.mul_assoc 3 (3^k),
      ← Nat.pow_succ', show k.succ = 63*m from kg, Nat.pow_mul 3, Nat.mul_left_comm (2^(96*m)), combine]
  exact Nat.le_of_eq (by ac_rfl)

/-- A widening multiplier band, with arbitrary gaps and possible repeats.
At length 9 U^26 the least seed exceeds U^24 if 1 ≤ M_i ≤ U throughout. -/
theorem widening (tr : Trace g y a n) (m : Nat) (hm : 9 ≤ m)
    (band : Band (16^m) a n) (long : 9*(16^m)^26 ≤ n) :
    (16^m)^24 < y 0 := by
  let U := 16^m
  let k := U^24
  have pos : 0 < U := Nat.pow_pos (by decide)
  have kp : 0 < k*U := Nat.mul_pos (Nat.pow_pos pos) pos
  have size : U^26 = k*U*U := by unfold k; rw [Nat.pow_succ U 25, Nat.pow_succ U 24]
  change 9*U^26 ≤ n at long
  have le : k ≤ n := Nat.le_trans (Nat.pow_le_pow_right pos (by decide : 24 ≤ 26)) (by omega)
  apply Nat.lt_of_not_ge
  intro small
  change y 0 ≤ k at small
  have below (i : Nat) (hi : i ≤ k) : y i < 3*(k*U) := by
    have h : 3*y i ≤ (3*y 0+5*i)*U := (height tr band i (by omega)).2
    have b := Nat.mul_le_mul_right U (show 3*y 0+5*i ≤ 8*k by omega)
    rw [Nat.mul_assoc 8] at b
    omega
  have high : 3*(k*U) ≤ y n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 3) pos)
    have h := (height tr band n (Nat.le_refl _)).1
    calc
      _ = 9*U^26 := by rw [size, show 9 = 3*3 by rfl]; ac_rfl
      _ ≤ n := long
      _ ≤ 3*U*y n := by change 3*U*y 0+n ≤ 3*U*y n at h; omega
  have diff := before_record tr k le (fun i hi => Nat.lt_of_lt_of_le (below i hi) high)
  have cut : Trace g y a k := ⟨fun i hi => tr.odd i (by omega),
    fun i hi => tr.pos i (by omega), fun i hi => tr.link i (by omega)⟩
  apply Nat.not_succ_le_self k
  apply sparse_cut cut diff m hm
  intro i hi
  change y i < 4*U^25
  rw [Nat.pow_succ U 24]
  exact Nat.lt_trans (below i hi) (Nat.mul_lt_mul_of_pos_right (by decide) kp)

end CollatzBalancedGaps
