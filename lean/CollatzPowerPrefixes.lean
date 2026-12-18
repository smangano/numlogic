import CollatzCutObstruction

/-!
# Every fixed positive binary prefix occurs on arbitrarily late powers of three

The proof uses only integer inequalities. Two powers in a common normalized
bin give a ratio of powers of three and two very close to one. Repeating
this ratio, in either direction, cannot skip the prescribed bin.
-/

namespace CollatzPowerPrefixes

open CollatzDescent

private theorem repeat_bin (f : Nat → Nat) (B : Nat) (small : ∀ n, f n < B) :
    ∃ i j, i < j ∧ f i = f j := by
  by_cases hit : ∃ i j, i < j ∧ f i = f j
  · exact hit
  have escape : ∀ b, ∃ N, ∀ i, N ≤ i → b ≤ f i := by
    intro b
    induction b with
    | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨N, lower⟩ := ih
      by_cases occurs : ∃ j, N ≤ j ∧ f j = b
      · obtain ⟨j, hj, eq⟩ := occurs
        refine ⟨j+1, ?_⟩
        intro i hi
        have h := lower i (by omega)
        have : f j ≠ f i := fun e => hit ⟨j, i, hi, e⟩
        omega
      · refine ⟨N, ?_⟩
        intro i hi
        have := lower i hi
        have ne : f i ≠ b := fun e => occurs ⟨i, hi, e⟩
        omega
  obtain ⟨N, lower⟩ := escape B
  exact False.elim (Nat.not_le_of_lt (small N) (lower N (Nat.le_refl _)))

private theorem tighten {a k x y : Nat} (ha : a ≤ k) (h : k*x < (k+1)*y) :
    a*x < (a+1)*y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  by_cases xy : y ≤ x
  · have := Nat.mul_le_mul_left d xy
    simp only [Nat.add_mul, Nat.one_mul] at h ⊢
    omega
  · have := Nat.mul_le_mul_left a (show x ≤ y by omega)
    rw [Nat.succ_mul]
    omega

private theorem near_powers (a : Nat) (ha : 0 < a) :
    ∃ b d : Nat, 3^b ≠ 2^d ∧ a*3^b < (a+1)*2^d ∧ a*2^d < (a+1)*3^b := by
  let l (i : Nat) := (3^i : Nat).log2
  let f (i : Nat) := a*3^i / 2^l i
  have pos (i : Nat) : 0 < 2^l i := Nat.pow_pos (by decide)
  have lo (i : Nat) : a ≤ f i :=
    (Nat.le_div_iff_mul_le (pos i)).mpr
      (Nat.mul_le_mul_left a (Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide)))))
  have hi (i : Nat) : f i < a*2 := by
    apply (Nat.div_lt_iff_lt_mul (pos i)).mpr
    have h : 3^i < 2^(l i+1) := Nat.lt_log2_self
    rw [Nat.pow_succ, Nat.mul_comm] at h
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left h ha
  obtain ⟨i, j, ij, eq⟩ := repeat_bin f (a*2) hi
  have lij : l i ≤ l j := by
    have h : 2^l i < 2^(l j+1) :=
      Nat.lt_of_le_of_lt (Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide) : 0 < 3^i)))
        (Nat.lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 3) ij) Nat.lt_log2_self)
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h)
  obtain ⟨b, ib⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt ij)
  obtain ⟨d, id⟩ := Nat.exists_eq_add_of_le lij
  have scale : 2^l j = 2^l i * 2^d := by rw [id, Nat.pow_add]
  have scale3 : a*3^j = a*3^i * 3^b := by rw [ib, Nat.pow_add, Nat.mul_assoc]
  have bin (n : Nat) : f n * 2^l n ≤ a*3^n ∧ a*3^n < (f n+1)*2^l n :=
    ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul (pos n)).mp (Nat.lt_succ_self (f n))⟩
  obtain ⟨li, ui⟩ := bin i
  obtain ⟨lj, uj⟩ := bin j
  rw [← eq, scale, scale3, ← Nat.mul_assoc] at lj uj
  refine ⟨b, d, ?_, tighten (lo i) ?_, tighten (lo i) ?_⟩
  · intro he
    have bp : 0 < b := by omega
    have h3 : 3^b % 2 = 1 := by rw [Nat.pow_mod, show 3%2 = 1 by decide, Nat.one_pow]
    cases d with
    | zero =>
      have := Nat.pow_lt_pow_right (by decide : 1 < 3) bp
      simp at he
      omega
    | succ d =>
      rw [he, Nat.pow_succ, Nat.mul_mod_left] at h3
      omega
  · apply Nat.lt_of_mul_lt_mul_right (a := 2^l i)
    calc
      _ = f i * 2^l i * 3^b := by ac_rfl
      _ < (f i+1) * 2^l i * 2^d := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ li) uj
      _ = _ := by ac_rfl
  · apply Nat.lt_of_mul_lt_mul_right (a := 2^l i)
    calc
      _ = f i * 2^l i * 2^d := by ac_rfl
      _ < (f i+1) * 2^l i * 3^b :=
        Nat.lt_of_le_of_lt lj (Nat.mul_lt_mul_of_pos_right ui (Nat.pow_pos (by decide)))
      _ = _ := by ac_rfl

/-- A ratio x/y > 1 eventually overcomes any fixed factor c. -/
private theorem overtake (x y c : Nat) (hy : 0 < y) (lt : y < x) :
    ∃ k, c*y^k < x^k := by
  have bernoulli (k : Nat) : (y+k)*y^k ≤ y*x^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have gap : (y+(k+1))*y ≤ (y+k)*x := by
        have h := Nat.mul_le_mul_left (y+k) lt
        rw [Nat.mul_succ] at h
        rw [← Nat.add_assoc, Nat.succ_mul]
        omega
      calc
        _ = (y+(k+1))*y*y^k := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (y+k)*x*y^k := Nat.mul_le_mul_right _ gap
        _ = (y+k)*y^k*x := by ac_rfl
        _ ≤ y*x^k*x := Nat.mul_le_mul_right x ih
        _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]
  refine ⟨y*c, Nat.lt_of_mul_lt_mul_left (a := y) ?_⟩
  rw [← Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (show y*c < y+y*c by omega) (Nat.pow_pos hy))
    (bernoulli (y*c))

private theorem cross_by (a b c x y : Nat) (hb : 0 < b) (start : b ≤ c)
    (hy : 0 < y) (close : a*x < (a+1)*y)
    (K : Nat) (done : c*y^K < b*x^K) :
    ∃ k ≤ K, c*y^k < b*x^k ∧ a*(b*x^k) < (a+1)*(c*y^k) := by
  induction K with
  | zero => simp at done; omega
  | succ k ih =>
    by_cases prev : c*y^k < b*x^k
    · obtain ⟨i, hi, found⟩ := ih prev
      exact ⟨i, by omega, found⟩
    · refine ⟨k+1, Nat.le_refl _, done, ?_⟩
      calc
        _ = (b*x^k)*(a*x) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (c*y^k)*(a*x) := Nat.mul_le_mul_right _ (Nat.le_of_not_gt prev)
        _ < (c*y^k)*((a+1)*y) :=
          Nat.mul_lt_mul_of_pos_left close (Nat.mul_pos (by omega) (Nat.pow_pos hy))
        _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- Crossing a threshold by repeated multiplication by a close ratio.
At the first crossing, the overshoot is less than one bin. -/
theorem cross (a b c x y : Nat) (hb : 0 < b) (start : b ≤ c)
    (hy : 0 < y) (lt : y < x) (close : a*x < (a+1)*y) :
    ∃ k, c*y^k < b*x^k ∧ a*(b*x^k) < (a+1)*(c*y^k) := by
  obtain ⟨k, hk⟩ := overtake x y c hy lt
  have done : c*y^k < b*x^k :=
    Nat.lt_of_lt_of_le hk (Nat.le_mul_of_pos_left _ hb)
  obtain ⟨i, _, found⟩ := cross_by a b c x y hb start hy close k done
  exact ⟨i, found⟩

/-- Every positive binary prefix occurs in powers of three beyond any cutoff.
The parameter u+1 is the number of discarded low binary digits. -/
theorem arbitrary_prefix (a M : Nat) (ha : 0 < a) :
    ∃ m u : Nat, M ≤ m ∧ 1 ≤ u ∧ 3^m / 2^(u+1) = a := by
  obtain ⟨b, d, ne, lt, gt⟩ := near_powers a ha
  rcases Nat.lt_or_gt_of_ne ne with lower | higher
  · let p := M + (a+1)*2^2
    have start : (a+1)*2^2 ≤ 3^p :=
      Nat.le_trans (show (a+1)*2^2 ≤ p by dsimp [p]; omega)
        (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by decide) p))
    obtain ⟨k, top, bot⟩ := cross a ((a+1)*2^2) (3^p) (2^d) (3^b)
      (Nat.mul_pos (by omega) (by decide)) start (Nat.pow_pos (by decide)) lower gt
    refine ⟨p+b*k, 1+d*k, by dsimp [p]; omega, by omega, Nat.div_eq_of_lt_le ?_ ?_⟩
    · apply Nat.le_of_lt
      apply Nat.lt_of_mul_lt_mul_right (a := a+1)
      rw [show 1+d*k+1 = 2+d*k by omega, Nat.pow_add 2 2 (d*k), Nat.pow_add 3 p (b*k),
          Nat.pow_mul 2 d k, Nat.pow_mul 3 b k]
      calc
        _ = a * ((a+1)*2^2*(2^d)^k) := by ac_rfl
        _ < (a+1)*(3^p*(3^b)^k) := bot
        _ = _ := by ac_rfl
    · rw [show 1+d*k+1 = 2+d*k by omega, Nat.pow_add 2 2 (d*k), Nat.pow_add 3 p (b*k),
          Nat.pow_mul 2 d k, Nat.pow_mul 3 b k, ← Nat.mul_assoc]
      exact top
  · let p := 2 + 3^M
    have start : 3^M ≤ a*2^p :=
      Nat.le_trans (show 3^M ≤ p by dsimp [p]; omega)
        (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_mul_of_pos_left _ ha))
    obtain ⟨k, bot, top⟩ := cross a (3^M) (a*2^p) (3^b) (2^d)
      (Nat.pow_pos (by decide)) start (Nat.pow_pos (by decide)) higher lt
    have hp : 2 ≤ p := Nat.le_add_right _ _
    refine ⟨M+b*k, p+d*k-1, by omega, by omega, Nat.div_eq_of_lt_le ?_ ?_⟩
    · rw [show p+d*k-1+1 = p+d*k by omega,
          Nat.pow_add 2 p (d*k), Nat.pow_add 3 M (b*k),
          Nat.pow_mul 2 d k, Nat.pow_mul 3 b k, ← Nat.mul_assoc]
      exact Nat.le_of_lt bot
    · apply Nat.lt_of_mul_lt_mul_left (a := a)
      rw [show p+d*k-1+1 = p+d*k by omega, Nat.pow_add 2 p (d*k), Nat.pow_add 3 M (b*k),
          Nat.pow_mul 2 d k, Nat.pow_mul 3 b k]
      calc
        _ < (a+1)*(a*2^p*(2^d)^k) := top
        _ = _ := by ac_rfl

/-- A prefix cannot be absent throughout arbitrarily long intervals.
The gap bound depends on the prefix, independently of the initial exponent. -/
theorem prefix_bounded_gaps (a : Nat) (ha : 0 < a) :
    ∃ B : Nat, ∀ N : Nat, ∃ m u : Nat,
      N ≤ m ∧ m ≤ N+B ∧ 1 ≤ u ∧ 3^m / 2^(u+1) = a := by
  obtain ⟨b, v, _, _, bin⟩ := arbitrary_prefix (2^a) 1 (Nat.pow_pos (by decide))
  let d := a + (v+1)
  have below := Nat.div_mul_le_self (3^b) (2^(v+1))
  rw [bin, ← Nat.pow_add] at below
  have lt : 2^d < 3^b := by
    have ne : 2^d ≠ 3^b := by
      have odd : 3^b % 2 = 1 := by rw [Nat.pow_mod, show 3%2 = 1 by decide, Nat.one_pow]
      have even : 2^d % 2 = 0 := by
        rw [show d = (a+v)+1 by dsimp [d]; omega, Nat.pow_succ, Nat.mul_mod_left]
      omega
    exact Nat.lt_of_le_of_ne below ne
  have close : a*3^b < (a+1)*2^d := by
    apply tighten (Nat.le_of_lt Nat.lt_two_pow_self)
    have h : 3^b < (2^a+1)*2^(v+1) := by
      apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp
      rw [bin]
      omega
    rw [show d = a+(v+1) from rfl, Nat.pow_add, Nat.mul_left_comm (2^a+1)]
    exact Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide))
  obtain ⟨K, big⟩ := overtake (3^b) (2^d) (4*a) (Nat.pow_pos (by decide)) lt
  refine ⟨b*K, fun N => ?_⟩
  let l := (3^N : Nat).log2
  have lo : 2^l ≤ 3^N := Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  have hi : 3^N < 2^(l+1) := Nat.lt_log2_self
  have start : 3^N ≤ a*2^(l+2) :=
    Nat.le_trans (Nat.le_of_lt hi) (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.le_mul_of_pos_left _ ha))
  have done : a*2^(l+2)*(2^d)^K < 3^N*(3^b)^K := by
    calc
      _ = 2^l*(4*a*(2^d)^K) := by rw [Nat.pow_add, show (2:Nat)^2 = 4 by decide]; ac_rfl
      _ < 2^l*(3^b)^K := Nat.mul_lt_mul_of_pos_left big (Nat.pow_pos (by decide))
      _ ≤ _ := Nat.mul_le_mul_right _ lo
  obtain ⟨k, le, bot, top⟩ := cross_by a (3^N) (a*2^(l+2)) (3^b) (2^d)
    (Nat.pow_pos (by decide)) start (Nat.pow_pos (by decide)) close K done
  refine ⟨N+b*k, l+2+d*k-1, by omega, Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _,
    by omega, Nat.div_eq_of_lt_le ?_ ?_⟩
  · rw [show l+2+d*k-1+1 = l+2+d*k by omega, Nat.pow_add 2 (l+2) (d*k),
        Nat.pow_add 3 N (b*k), Nat.pow_mul 2 d k, Nat.pow_mul 3 b k, ← Nat.mul_assoc]
    exact Nat.le_of_lt bot
  · apply Nat.lt_of_mul_lt_mul_left (a := a)
    rw [show l+2+d*k-1+1 = l+2+d*k by omega, Nat.pow_add 2 (l+2) (d*k),
        Nat.pow_add 3 N (b*k), Nat.pow_mul 2 d k, Nat.pow_mul 3 b k]
    calc
      _ < (a+1)*(a*2^(l+2)*(2^d)^k) := top
      _ = _ := by ac_rfl

/-- Even the bounded-value fragment of the endpoint test is equivalent
to Collatz. The coefficient 15 and the threshold are those of the
balanced-record test. No reachability or lower height is imposed. -/
theorem bounded_cut_tests_iff_collatz :
    CollatzCutObstruction.BoundedCutTests ↔
      ∀ n : Nat, 0 < n → ∃ t, iterate n t = 1 :=
  ⟨CollatzCutObstruction.convergence_of_bounded_cut_tests arbitrary_prefix,
   CollatzCutObstruction.bounded_cut_tests_of_convergence⟩

/-- The proposed eventual uniform score bound implies Collatz. It suffices
to assume the bound at the last permitted length, j = 5m. -/
theorem collatz_of_eventual_endpoint_test
    (M : Nat)
    (bound : ∀ m u : Nat, M ≤ m → 1 ≤ u →
      let z := 2 * (3^m / 2^(u+1)) + 1
      (∀ j : Nat, 0 < j → j ≤ 5*m → j < 2 * oddCount z j) →
      28 * oddCount z (5*m) ≤ 15 * (5*m) + 2*m + 15) :
    ∀ n : Nat, 0 < n → ∃ t, iterate n t = 1 := by
  apply bounded_cut_tests_iff_collatz.mp
  exact fun _ => ⟨M, fun m u hm hu _ => bound m u hm hu⟩

/-- Even arbitrarily long intervals of good exponents suffice.
The bound here only tests the endpoint, and the score ceiling is relaxed
to 5m. In particular a failure of Collatz forces violations with bounded gaps. -/
theorem collatz_of_long_clean_intervals
    (clean : ∀ B : Nat, ∃ N : Nat, ∀ m u : Nat, N ≤ m → m ≤ N+B → 1 ≤ u →
      let z := 2 * (3^m / 2^(u+1)) + 1
      (∀ j : Nat, 0 < j → j ≤ 5*m → j < 2 * oddCount z j) →
      28 * oddCount z (5*m) ≤ 15 * (5*m) + 5*m) :
    ∀ n : Nat, 0 < n → ∃ t, iterate n t = 1 := by
  apply CollatzCutObstruction.convergence_of_one_test
  intro a ha
  obtain ⟨B, frequent⟩ := prefix_bounded_gaps a ha
  obtain ⟨N, interval⟩ := clean (B+6)
  obtain ⟨m, u, lo, hi, hu, cut⟩ := frequent (N+6)
  have test := interval m u (by omega) (by omega) hu
  dsimp only at test
  rw [cut] at test
  exact ⟨m, by omega, test⟩

end CollatzPowerPrefixes
