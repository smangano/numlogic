import CollatzHankelGrowth

/-!
# Recovering actual machine steps from scaled divisibility

Even when a fixed positive multiplier appears in the divisibility tests,
the tests at later clocks remove every factor of two in that multiplier.
At each clock the two candidate corrections then differ in the next bit,
so the surviving correction must be the one used by the integer orbit.
-/

namespace CollatzBitRealize

open CollatzHankelGrowth

/-- The factor at each clock contains exactly one new factor of two. -/
theorem precise (z b : Nat → Nat) (z0 : z 0 = 1)
    (zs : ∀ i, z (i+1) = if b i = 0 then 6*z i else 2*z i) (i : Nat) :
    2^i ∣ z i ∧ ¬ 2^(i+1) ∣ z i := by
  induction i with
  | zero => rw [z0]; decide
  | succ i ih =>
    rw [zs, Nat.pow_succ' (n := i+1), Nat.pow_succ' (n := i)]
    split
    · rw [show 6 = 2*3 by rfl, Nat.mul_assoc, Nat.mul_dvd_mul_iff_left (by decide),
        Nat.mul_dvd_mul_iff_left (by decide)]
      refine ⟨Nat.dvd_mul_left_of_dvd ih.1 3, fun d => ih.2 ?_⟩
      exact (Nat.Coprime.pow_left (i+1) (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left
        (by rw [Nat.pow_succ']; exact d)
    · rw [Nat.mul_dvd_mul_iff_left (by decide), Nat.mul_dvd_mul_iff_left (by decide),
        ← Nat.pow_succ']
      exact ih

/-- A multiplier fixed across all precisions can be canceled. Each time
it is halved, use divisibility at the next clock and work back once. -/
theorem cancel (K : Nat) (b v : Nat → Nat) (hk : 0 < K)
    (db : ∀ i, 2^i ∣ b i) (vs : ∀ i, v (i+1) = 3*v i + b i)
    (dv : ∀ i, 2^i ∣ K * v i) : ∀ i, 2^i ∣ v i := by
  induction K using Nat.strongRecOn with
  | ind K ih =>
    by_cases even : K%2 = 0
    · apply ih (K/2) (by omega) (by omega)
      intro i
      have h := dv (i+1)
      rw [Nat.pow_succ', show K = 2*(K/2) by omega, Nat.mul_assoc,
          Nat.mul_dvd_mul_iff_left (by decide), vs, Nat.mul_add, Nat.mul_left_comm _ 3] at h
      have tail := Nat.dvd_mul_left_of_dvd (db i) (K/2)
      exact (Nat.Coprime.pow_left i (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left
        ((Nat.dvd_add_left tail).mp h)
    · have odd : Nat.Coprime 2 K := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, show K%2 = 1 by omega]
        decide
      exact fun i => (odd.pow_left i).dvd_of_dvd_mul_left (dv i)

private theorem unique (m z a b c : Nat) (sep : ¬ m ∣ z)
    (left : b = 0 ∨ b = z) (right : c = 0 ∨ c = z)
    (db : m ∣ a+b) (dc : m ∣ a+c) : b = c := by
  rcases left with rfl | rfl <;> rcases right with rfl | rfl
  · rfl
  · exact False.elim (sep ((Nat.dvd_add_right db).mp dc))
  · exact False.elim (sep ((Nat.dvd_add_right dc).mp db))
  · rfl

theorem realize (x K : Nat) (z b v : Nat → Nat) (hk : 0 < K) (z0 : z 0 = 1)
    (v0 : v 0 = x) (zs : ∀ i, z (i+1) = if b i = 0 then 6*z i else 2*z i)
    (bs : ∀ i, b i = 0 ∨ b i = z i) (vs : ∀ i, v (i+1) = 3*v i + b i)
    (dv : ∀ i, 2^i ∣ K * v i) : ∀ i, b i = forcing false x i := by
  have bits := precise z b z0 zs
  have db (i : Nat) : 2^i ∣ b i := by
    rcases bs i with h | h
    · rw [h]; exact Nat.dvd_zero _
    · rw [h]; exact (bits i).1
  have exactDiv := cancel K b v hk db vs dv
  have choose (i : Nat) (sz : z i = scale false x i) (sv : v i = lifted false x i) :
      b i = forcing false x i := by
    apply unique (2^(i+1)) (z i) (3*v i) _ _ (bits i).2 (bs i)
    · rw [sz]
      simp only [forcing, digit, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split <;> simp
    · rw [← vs]
      exact exactDiv _
    · rw [sv, ← lifted_step]
      exact Nat.dvd_mul_right_of_dvd (scale_dvd _ _ _) _
  have match_state (i : Nat) : z i = scale false x i ∧ v i = lifted false x i := by
    induction i with
    | zero => simp [z0, v0, scale, lifted, state, CollatzDyadicGuard.run]
    | succ i ih =>
      have hb := choose i ih.1 ih.2
      constructor
      · rw [zs, hb, ih.1, scale]
        have pos := Nat.ne_of_gt (scale_pos false x i)
        simp only [forcing, digit, factor, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        split <;> simp [pos]
      · rw [vs, hb, ih.2, lifted_step]
  exact fun i => choose i (match_state i).1 (match_state i).2

end CollatzBitRealize
