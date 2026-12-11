import CollatzBitRealize

/-!
# When a recurrent continuation is the integer trajectory

A candidate follows the local binary scaling rules and agrees with the
actual corrections for a finite prefix. Bounded recurrence order gives a
small annihilator. Divisibility inside the prefix makes it annihilate the
scaled states forever. Removing roots at three yields a fixed multiplier
for the dyadic tests, which suffices to recover every actual bit.
-/

namespace CollatzIntegerRigidity

open CollatzHankelBox CollatzHankelGrowth CollatzBitRealize

private theorem congr_at (p : List Int) (a b : Nat → Nat) (i n : Nat)
    (same : ∀ j < n, a j = b j) (fits : i + p.length ≤ n) :
    applyAt p a i = applyAt p b i := by
  induction p generalizing i with
  | nil => rfl
  | cons c p ih =>
    rw [List.length_cons] at fits
    rw [cons_at, cons_at, same i (by omega), ih (i+1) (by omega)]

private theorem quotient_length (p : List Int) : (quotient p).length = p.length := by
  induction p with
  | nil => rfl
  | cons c p ih => simp [quotient, ih]

private def build (x : Nat) (b : Nat → Nat) : Nat → Nat
  | 0 => x
  | i+1 => 3 * build x b i + b i

/-- Once a small relation fits the candidate everywhere, the initial
agreement forces that same relation on its scaled states everywhere. -/
private theorem states_vanish (x n r : Nat) (b : Nat → Nat)
    (enough : 2*r+1 ≤ n) (small : budget r * x < 2^(n-2*r))
    (same : ∀ i < n, b i = forcing false x i) (p : List Int)
    (len : p.length = 2*r+1) (cap : weight p ≤ budget r)
    (ann : ∀ i, applyAt p b i = 0) :
    ∀ i, applyAt p (build x b) i = 0 := by
  have match_v (i : Nat) (hi : i < n) : build x b i = lifted false x i := by
    induction i with
    | zero => simp [build, lifted, scale, state, CollatzDyadicGuard.run]
    | succ i ih => rw [build, ih (by omega), same i (by omega), lifted_step]
  have ann0 (i : Nat) (hi : i < n-2*r) : applyAt p (forcing false x) i = 0 := by
    rw [← congr_at p _ _ i n same (by omega), ann]
  have init := vanishing (lifted_step false x) p (n-2*r) ann0
    (fun j => Nat.dvd_mul_right_of_dvd
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_add_right _ j)) (scale_dvd _ _ _)) _)
    (Nat.lt_of_le_of_lt (at_bound p _ 0 x (initial_bound false x))
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ cap) small)) 0 (Nat.zero_le _)
  intro i
  induction i with
  | zero => rw [congr_at p _ _ 0 n match_v (by omega), init]
  | succ i ih => rw [at_step (v := build x b) (b := b) (fun _ => rfl), ih, ann]; simp

/-- Divide away roots at three until evaluation gives a nonzero
multiplier. Each division leaves the length fixed and lowers the weight. -/
private theorem multiplier (x n r : Nat) (b : Nat → Nat)
    (enough : 2*r+1 ≤ n) (small : budget r * x < 2^(n-2*r))
    (same : ∀ i < n, b i = forcing false x i)
    (db : ∀ i, 2^i ∣ b i) (p : List Int)
    (len : p.length = 2*r+1) (pos : 0 < weight p) (cap : weight p ≤ budget r)
    (ann : ∀ i, applyAt p b i = 0) :
    ∃ K > 0, ∀ i, 2^i ∣ K * build x b i := by
  have zero := states_vanish x n r b enough small same p len cap ann
  have link (i : Nat) : build x b (i+1) = 3 * build x b i + b i := rfl
  by_cases root : value p = 0
  · have dec : weight (quotient p) < weight p := by
      have := division_bound p
      omega
    have pos' : 0 < weight (quotient p) := by
      have nz := division_zero p root
      omega
    apply multiplier x n r b enough small same db (quotient p)
      ((quotient_length p).trans len) pos' (by omega)
    intro i
    have h := zero i
    rwa [at_division link, root, Int.zero_mul, Int.zero_add] at h
  · refine ⟨(value p).natAbs, Int.natAbs_pos.mpr root, fun i => ?_⟩
    have div := at_dvd (quotient p) b i (2^i)
      (fun j => Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_add_right _ j)) (db _))
    have h := zero i
    rw [at_division link] at h
    have eq : applyAt (quotient p) b i = -(value p * (build x b i : Int)) := by omega
    rwa [eq, Int.ofNat_dvd_left, Int.natAbs_neg, Int.natAbs_mul,
      Int.natAbs_natCast] at div
termination_by weight p

theorem rigid (x w n r : Nat) (z b : Nat → Nat) (width : x < 2^w)
    (long : 16*r + 3 + w ≤ n) (z0 : z 0 = 1)
    (zs : ∀ i, z (i+1) = if b i = 0 then 6*z i else 2*z i)
    (bs : ∀ i, b i = 0 ∨ b i = z i) (ann : ∀ m, Recurs b r m)
    (same : ∀ i < n, b i = forcing false x i) : b = forcing false x := by
  obtain ⟨p,len,pos,cap,init⟩ := small_relation false x r id
  have initial (i : Nat) (hi : i < r) : applyAt p b i = 0 := by
    rw [congr_at p _ _ i n same (by omega)]
    exact init i hi
  have all (i : Nat) : applyAt p b i = 0 :=
    propagate b r (i+1) p len (ann _) initial i (by omega)
  have small : budget r * x < 2^(n-2*r) := by
    calc
      _ ≤ 2^(14*r+3) * x := Nat.mul_le_mul_right _ (budget_bits r)
      _ < 2^(14*r+3) * 2^w := Nat.mul_lt_mul_of_pos_left width (Nat.two_pow_pos _)
      _ ≤ 2^(n-2*r) := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have db (i : Nat) : 2^i ∣ b i := by
    rcases bs i with e | e
    · rw [e]; exact Nat.dvd_zero _
    · rw [e]; exact (precise z b z0 zs i).1
  obtain ⟨K,hk,dv⟩ := multiplier x n r b (by omega) small same db p len pos cap all
  exact funext (realize x K z b (build x b) hk z0 rfl zs bs (fun _ => rfl) dv)

end CollatzIntegerRigidity
