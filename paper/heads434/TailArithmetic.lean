import SmallMachineRankCore
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Excluding affine rays on unary tails

The period needed to rule out an entire ray depends only on the pumping
period. In particular it is independent of the additive threshold, which
may change when a longer prefix is fixed.
-/

namespace SmallMachineRank.Tail

private theorem escape {S : ℕ → ℕ → Prop}
    (wf : WellFounded (fun y x => S x y)) {P : ℕ → Prop} (x : ℕ) (hx : P x)
    (step : ∀ i, P i → ∃ j, S i j ∧ P j) : False := by
  suffices ∀ i, ¬ P i from this x hx
  intro i
  induction i using wf.induction with
  | h i ih =>
    intro hi
    obtain ⟨j, hij, hj⟩ := step i hi
    exact ih j hij hj

/-- Choose a starting point as large as needed in one residue class. -/
private theorem start {u w : ℕ} (hu : 0 < u) (cop : Nat.Coprime u w) (e n C : ℕ) :
    ∃ x, C ≤ x ∧ u^n ∣ w*x + u*e := by
  let r := w*C + u*e
  let M := u^n
  have pos : 0 < M := Nat.pow_pos hu
  obtain ⟨k,_,h⟩ := Nat.exists_mul_mod_eq_of_coprime (M*r-r)
    (cop.symm.pow_right n) (Nat.ne_of_gt pos)
  have mod : w*k ≡ M*r-r [MOD M] := h
  have eq := mod.add_right r
  rw [Nat.sub_add_cancel (Nat.le_mul_of_pos_left r pos)] at eq
  refine ⟨k+C,by omega,?_⟩
  rw [Nat.mul_add, Nat.add_assoc]
  exact (eq.dvd_iff (dvd_refl M)).mpr (dvd_mul_right M r)

/-- With u and v coprime, one step x ↦ e + v*x/u consumes at most one
factor of u from (v-u)*x + u*e. Each step gains at least x/q. -/
private theorem accumulate {S : ℕ → ℕ → Prop} {q u v e : ℕ}
    (trans : ∀ x y z, S x y → S y z → S x z)
    (hu : 0 < u) (le : u ≤ q) (hv : u < v) (cop : Nat.Coprime u (v-u))
    (ray : ∀ k : ℕ, S (u*k) (e+v*k)) (n x : ℕ)
    (dx : u^n ∣ (v-u)*x + u*e) :
    ∃ y, (x = y ∨ S x y) ∧ q*x + n*x ≤ q*y := by
  induction n generalizing x with
  | zero => exact ⟨x, Or.inl rfl, by simp⟩
  | succ n ih =>
    rw [pow_succ'] at dx
    have ux : u ∣ x := cop.dvd_of_dvd_mul_left
      ((Nat.dvd_add_iff_left (dvd_mul_right u e)).mpr (dvd_trans (dvd_mul_right u _) dx))
    obtain ⟨k,rfl⟩ := ux
    rw [Nat.mul_left_comm (v-u) u, ← Nat.mul_add] at dx
    have dy : u^n ∣ (v-u)*(e+v*k) + u*e := by
      rw [show (v-u)*(e+v*k) + u*e = v*((v-u)*k+e) by
        rw [Nat.mul_add, Nat.mul_left_comm (v-u) v, Nat.mul_add v, Nat.add_right_comm,
          ← Nat.add_mul, Nat.sub_add_cancel hv.le, Nat.add_comm]]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mul_dvd_mul_left hu dx) _
    obtain ⟨y,step,rest⟩ := ih _ dy
    have near : u*k + k ≤ e + v*k := by
      rw [← Nat.succ_mul]
      exact Nat.le_trans (Nat.mul_le_mul_right k hv) (Nat.le_add_left _ _)
    refine ⟨y,Or.inr ?_,?_⟩
    · rcases step with rfl | lt
      · exact ray k
      · exact trans _ _ _ (ray k) lt
    · have gain := Nat.mul_le_mul_left q near
      rw [Nat.mul_add q (u*k)] at gain
      have := Nat.mul_le_mul_right k le
      have := Nat.mul_le_mul_left n (show u*k ≤ e+v*k by omega)
      rw [Nat.succ_mul]
      omega

/-- A transitive, well-founded relation admitting sufficiently tall vertical
pumps cannot contain a whole affine ray at an aligned positive offset. -/
theorem no_ray (S : ℕ → ℕ → Prop)
    (trans : ∀ x y z, S x y → S y z → S x z)
    (wf : WellFounded (fun y x => S x y)) (q C H : ℕ)
    (hq : 0 < q) (hc : 0 < C) (hh : 0 < H)
    (div : ∀ u, 0 < u → u ≤ q → u ∣ H)
    (stretch : ∀ i j, C + q*i ≤ j → S i j → ∀ k, S i (j+k*H)) :
    ∀ e, 0 < e → H ∣ e → ∀ u v : ℕ, 0 < u → u ≤ q →
      ¬(∀ k : ℕ, S (u*k) (e+v*k)) := by
  intro e he de u v hu le ray
  have ud : u ∣ H := div u hu le
  rcases Nat.lt_trichotomy u v with uv | rfl | vu
  · -- Scale by H and reduce the slope v/u to n/m.
    let g := Nat.gcd u v
    let m := u/g
    let n := v/g
    have gp : 0 < g := Nat.gcd_pos_of_pos_left v hu
    have um : g*m = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
    have vn : g*n = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
    have mp : 0 < m := Nat.pos_of_mul_pos_left (show 0 < g*m by omega)
    have mq : m ≤ q := by dsimp [m]; exact (Nat.div_le_self u g).trans le
    have mn : m < n := Nat.lt_of_mul_lt_mul_left (show g*m < g*n by omega)
    have cop := (Nat.coprime_sub_self_right mn.le).mpr (Nat.coprime_div_gcd_div_gcd gp)
    obtain ⟨E,rfl⟩ := de
    obtain ⟨a,ha⟩ := dvd_trans (Nat.gcd_dvd_left u v) ud
    change H = g*a at ha
    let R (x y : ℕ) := S (H*x) (H*y)
    have grow (k : ℕ) : R (m*k) (E+n*k) := by
      dsimp [R]
      rw [Nat.mul_add, show H*(m*k) = u*(a*k) by rw [← um,ha]; ring,
        show H*(n*k) = v*(a*k) by rw [← vn,ha]; ring]
      exact ray _
    have tr (x y z : ℕ) : R x y → R y z → R x z := trans _ _ _
    have well : WellFounded (fun y x => R x y) := InvImage.wf (fun x => H*x) wf
    let P (x : ℕ) := C ≤ x ∧ m^(q*q) ∣ (n-m)*x+m*E
    obtain ⟨x₀,h₀⟩ := start mp cop E (q*q) C
    apply escape well (P := P) x₀ h₀
    rintro x ⟨large,dx⟩
    obtain ⟨y,xy,bound⟩ := accumulate tr mp mq mn cop grow (q*q) x dx
    have high : C + q*x ≤ y := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [Nat.mul_add, ← Nat.mul_assoc]
      have := Nat.mul_le_mul_left q large
      omega
    have lt : x < y := by have := Nat.le_mul_of_pos_left x hq; omega
    obtain ⟨z,yz,dz⟩ := start mp cop E (q*q) y
    refine ⟨z,?_,by omega,dz⟩
    have tall : C + q*(H*x) ≤ H*y := by
      have b := Nat.mul_le_mul_left H high
      rw [Nat.mul_add, Nat.mul_left_comm H q] at b
      have := Nat.le_mul_of_pos_left C hh
      omega
    have step := stretch _ _ tall (xy.resolve_left (Nat.ne_of_lt lt)) (z-y)
    rw [Nat.mul_comm (z-y), ← Nat.mul_add, Nat.add_sub_of_le yz] at step
    exact step
  · apply escape wf (P := fun i => u ∣ i) 0 (dvd_zero _)
    intro i hi
    obtain ⟨k,rfl⟩ := hi
    exact ⟨_, ray k, Nat.dvd_add (dvd_trans ud de) (dvd_mul_right _ _)⟩
  · have diff : u - v ∣ e := dvd_trans (div (u-v) (by omega) (by omega)) de
    obtain ⟨k, hk⟩ := diff
    have loop : e+v*k = u*k := by
      rw [hk, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt vu)]
    have r := ray k
    rw [loop] at r
    apply escape wf (P := fun i => i = u*k) (u*k) rfl
    rintro i rfl
    exact ⟨_, r, rfl⟩

end SmallMachineRank.Tail
