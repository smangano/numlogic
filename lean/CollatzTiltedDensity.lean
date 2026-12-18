import CollatzTiltedFamily

/-!
# A uniform bound on exceptions to the 7/13 return test

For k in any interval of length 2^t, the first two odd steps are fixed
and the next t decisions split exactly in half at each lift. Weight an
odd decision by seven and an even decision by six. The resulting exact
sum gives a power saving for the full, seed-dependent bit-length test.
No independence of successive decisions for a single seed is assumed.
-/

namespace CollatzTiltedDensity

open CollatzDescent CollatzRunDescent CollatzTiltedFamily

/-- A return includes equality and must occur after at least one step. -/
def Returns (k : Nat) : Prop :=
  ∃ j, 0 < j ∧ j ≤ (seed k).log2 + 1 ∧ 13 * oddCount (seed k) j ≤ 7 * j

/-- Sum over the integers a, ..., a+len-1. -/
def total (f : Nat → Nat) (a len : Nat) : Nat := ((List.range' a len).map f).sum

open Classical in
noncomputable def miss (k : Nat) : Nat := if Returns k then 0 else 1

noncomputable def failures (a len : Nat) := total miss a len

private theorem total_pair (f g : Nat → Nat) (d c : Nat)
    (pair : ∀ k, f k + f (k+d) = c * g k) (a len : Nat) :
    total f a len + total f (a+d) len = c * total g a len := by
  induction len generalizing a with
  | zero => simp [total]
  | succ n ih =>
    have cons (v : Nat → Nat) (b : Nat) : total v b (n+1) = v b + total v (b+1) n := by
      simp [total, List.range'_succ]
    rw [cons, cons f, cons g, show a+d+1 = a+1+d by omega, Nat.mul_add]
    have := ih (a+1)
    have := pair a
    omega

private theorem total_split (f : Nat → Nat) (a d : Nat) :
    total f a (d+d) = total f a d + total f (a+d) d := by
  unfold total
  rw [← List.range'_append, List.map_append, List.sum_append, Nat.one_mul]

/-- Weight of the first t+2 decisions. -/
def weight (t k : Nat) : Nat :=
  let b := oddCount (seed k) (t+2)
  7^b * 6^(t+2-b)

private theorem weight_step (t k : Nat) :
    weight (t+1) k = (if iterate (seed k) (t+2) % 2 = 0 then 6 else 7) * weight t k := by
  have le := oddCount_le (seed k) (t+2)
  unfold weight
  simp only [show t+1+2 = t+2+1 by omega, oddCount_add_steps (seed k) (t+2) 1,
    oddCount_succ (iterate (seed k) (t+2)) 0, oddCount_zero, Nat.add_zero]
  split
  · rw [Nat.add_zero, show t+2+1-oddCount (seed k) (t+2) = t+2-oddCount (seed k) (t+2)+1
      by omega, Nat.pow_succ]
    ac_rfl
  · rw [show t+2+1-(oddCount (seed k) (t+2)+1) = t+2-oddCount (seed k) (t+2) by omega,
        Nat.pow_succ]
    ac_rfl

/-- The two lifts share their history and have opposite next parities. -/
theorem weight_pair (t k : Nat) :
    weight (t+1) k + weight (t+1) (k+2^t) = 13 * weight t k := by
  obtain ⟨q, lift⟩ := seed_lift k t
  have old : weight t (k+2^t) = weight t k := by
    unfold weight
    rw [lift, oddCount_add_pow_mul]
  have flip : (3 ^ oddCount (seed k) (t+2) * (2*q+1)) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod, show 3 % 2 = 1 by decide, Nat.one_pow]
    omega
  rw [weight_step, weight_step, old, lift, iterate_add_pow_mul, Nat.add_mod _ _ 2, flip]
  split <;> split <;> omega

theorem weight_total (t a : Nat) :
    total (weight t) a (2^t) = 49 * 13^t := by
  induction t with
  | zero =>
    have b : oddCount (seed a) 2 = 2 := by
      have residue := seed_mod_four a
      have first : seed a % 2 ≠ 0 := by omega
      have next : step (seed a) % 2 ≠ 0 := by rw [step, if_neg first]; omega
      simp [oddCount, first, next]
    have h : weight 0 a = 49 := by unfold weight; rw [show 0+2 = 2 by decide, b]
    simp [total, List.range'_succ, h]
  | succ t ih =>
    rw [Nat.pow_succ 2 t, Nat.mul_two, total_split,
        total_pair _ _ _ _ (weight_pair t), ih, Nat.pow_succ]
    ac_rfl


private theorem seed_width (n k : Nat) (hk : 2*n ≤ k) :
    13*n+2 ≤ (seed k).log2 + 1 := by
  have lower : 2^(13*n+1) ≤ seed k := by
    have bound : (2:Nat) ^ (13*n+5) ≤ 3 ^ (8*k+6) :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (show 13*n+5 ≤ 8*k+6 by omega))
        (Nat.pow_le_pow_left (by decide) _)
    rw [show 13*n+5 = 13*n+1+4 by omega, Nat.pow_add, show (2:Nat)^4 = 16 by decide] at bound
    have := Nat.two_pow_pos (13*n+1)
    unfold seed
    omega
  have h := Nat.lt_of_le_of_lt lower Nat.lt_log2_self
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  omega

/-- At the test time 13n+2 a surviving word needs at least 7n+2 odd steps. -/
theorem cost_of_miss (n k : Nat) (hk : 2*n ≤ k) :
    49 * (7^7 * 6^6)^n * miss k ≤ weight (13*n) k := by
  by_cases ok : Returns k
  · simp [miss, ok]
  have high : 7*n+2 ≤ oddCount (seed k) (13*n+2) := by
    apply Nat.le_of_not_gt
    intro low
    exact ok ⟨13*n+2, by omega, seed_width n k hk, by omega⟩
  have le := oddCount_le (seed k) (13*n+2)
  let b := oddCount (seed k) (13*n+2)
  let d := b-(7*n+2)
  have split : 6*n = d+(13*n+2-b) := by dsimp only [d, b]; omega
  have eq : 7*n+2+d = b := by dsimp only [d, b]; omega
  have charge : 49 * (7^7 * 6^6)^n = 7^(7*n+2) * 6^(6*n) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.pow_add, show 49 = 7^2 by decide]
    ac_rfl
  rw [charge, miss, if_neg ok, Nat.mul_one, split, Nat.pow_add 6 d]
  calc
    _ ≤ 7^(7*n+2) * (7^d * 6^(13*n+2-b)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by rw [← Nat.mul_assoc, ← Nat.pow_add, eq]; rfl

private theorem charge_total (n a len : Nat) :
    49 * (7^7 * 6^6)^n * failures a len ≤
      total (weight (13*n)) a len + 49 * (7^7 * 6^6)^n * (2*n-a) := by
  unfold failures
  let C := 49 * (7^7 * 6^6)^n
  change C * total miss a len ≤ total (weight (13*n)) a len + C * (2*n-a)
  induction len generalizing a with
  | zero => simp [total]
  | succ len ih =>
    have cons (v : Nat → Nat) : total v a (len+1) = v a + total v (a+1) len := by
      simp [total, List.range'_succ]
    rw [cons, cons, Nat.mul_add]
    have tail := ih (a+1)
    by_cases hk : 2*n ≤ a
    · have bound : C * miss a ≤ weight (13*n) a := cost_of_miss n a hk
      rw [show 2*n-(a+1) = 0 by omega, Nat.mul_zero] at tail
      omega
    · have bound : C * miss a ≤ C := by unfold miss; split <;> simp
      rw [show 2*n-a = 2*n-(a+1)+1 by omega, Nat.mul_add, Nat.mul_one]
      omega

/-- Uniform in the interval start, with an allowance for small seeds. -/
theorem interval_bound (a n : Nat) :
    (7^7 * 6^6)^n * failures a (8192^n) ≤
      (13^13)^n + (7^7 * 6^6)^n * (2*n-a) := by
  have h := charge_total n a (2^(13*n))
  rw [weight_total, Nat.pow_mul 2, Nat.pow_mul 13, show (2:Nat)^13 = 8192 by decide,
    Nat.mul_assoc 49, Nat.mul_assoc 49 _ (2*n-a), ← Nat.mul_add] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

/-- Beyond 2n, at most 7883^n out of 8192^n consecutive parameters miss
the deadline. In particular the exceptional fraction tends to zero. -/
theorem power_saving (a n : Nat) (ha : 2*n ≤ a) :
    failures a (8192^n) ≤ 7883^n := by
  have h := interval_bound a n
  rw [Nat.sub_eq_zero_of_le ha, Nat.mul_zero, Nat.add_zero] at h
  have cmp := Nat.pow_le_pow_left
    (show (13:Nat)^13 ≤ (7^7 * 6^6) * 7883 by decide) n
  rw [Nat.mul_pow (7^7 * 6^6)] at cmp
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h cmp) (Nat.pow_pos (by decide))

end CollatzTiltedDensity
