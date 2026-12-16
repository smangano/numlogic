import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Data.Finset.Card

/-!
# Occupancy of a leading binary block over selected exponent intervals

At a good denominator Q of log₂ 3, approximate each s log₂ 3 by
s p / Q for 0 ≤ s < 2Q. The resulting integer p s − Q v lies in
a short interval whenever H 3^s has prefix P at binary place v.
Coprimality recovers s from this integer and the half of [0,2Q)
containing s. The estimate is uniform in the scale H.
-/

namespace SmallMachineRank.Low
open Real

private noncomputable def slope : ℝ := log 3 / log 2

private theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

private theorem slope_bounds : 0 < slope ∧ slope < 2 := by
  refine ⟨div_pos (log_pos (by norm_num)) log_two_pos,
    (div_lt_iff₀ log_two_pos).mpr ?_⟩
  have h := Real.log_lt_log (x := 3) (y := (2:ℝ)^2) (by norm_num) (by norm_num)
  rw [log_pow] at h
  norm_num at h
  exact h

private theorem irrational_slope : Irrational slope := by
  rintro ⟨r,hr⟩
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  rw [Rat.cast_def] at hr
  have e := (div_eq_iff hd.ne').mp hr
  have pn : 0 < r.num := by
    have hp := mul_pos slope_bounds.1 hd
    rw [← e] at hp
    exact_mod_cast hp
  have h : (3 : ℝ)^r.den = 2^r.num.toNat := by
    apply Real.log_injOn_pos (pow_pos (by norm_num : (0:ℝ) < 3) r.den)
      (pow_pos (by norm_num : (0:ℝ) < 2) r.num.toNat)
    rw [log_pow,log_pow,← Int.cast_natCast r.num.toNat,Int.toNat_of_nonneg pn.le,e]
    unfold slope
    have := log_two_pos
    field_simp
  have eq : (3 : ℕ)^r.den = 2^r.num.toNat := by exact_mod_cast h
  have odd : (3 : ℕ)^r.den % 2 = 1 := by
    rw [Nat.pow_mod, show 3%2 = 1 by decide,Nat.one_pow]
  rw [eq,Nat.pow_mod,show 2%2 = 0 by decide,zero_pow (by omega : r.num.toNat ≠ 0)] at odd
  omega

private theorem good_grid (N : ℕ) :
    ∃ r : ℚ, N ≤ r.den ∧ |slope - r| < 1 / (r.den : ℝ)^2 := by
  let nums := Finset.Icc (-(N:ℤ)) (3*N)
  let small := (nums ×ˢ Finset.range N).image (fun u => (u.1:ℚ) / u.2)
  have infinite := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational irrational_slope
  obtain ⟨r,hr,hn⟩ := infinite.exists_notMem_finset small
  refine ⟨r,?_,hr⟩
  by_contra! h
  apply hn
  apply Finset.mem_image.mpr
  refine ⟨(r.num,r.den), Finset.mem_product.mpr ⟨?_,Finset.mem_range.mpr h⟩,r.num_div_den⟩
  apply Finset.mem_Icc.mpr
  have hd : (1:ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have approx : |slope - r| < 1 := lt_of_lt_of_le hr
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (one_le_pow₀ hd) |>.trans_eq (by norm_num))
  rw [Rat.cast_def] at approx
  have ⟨low,high⟩ := abs_lt.mp approx
  have hp : (0:ℝ) < r.den := by linarith
  have lb := (lt_div_iff₀ hp).mp (show (-1:ℝ) < r.num / (r.den:ℝ) by
    linarith [slope_bounds.1])
  have ub := (div_lt_iff₀ hp).mp (show r.num / (r.den:ℝ) < 3 by
    linarith [slope_bounds.2])
  have hN : (r.den:ℝ) < N := by exact_mod_cast h
  have pair : -(N:ℝ) ≤ r.num ∧ (r.num:ℝ) ≤ 3*N := by constructor <;> linarith
  exact_mod_cast pair

private noncomputable def center (H P : ℕ) : ℝ := (log P - log H) / log 2

/-- Each eligible prefix occupies a logarithmic interval of length at most 2/B. -/
private theorem bin {H B P s v : ℕ} (hH : 0 < H) (hB : 0 < B) (hP : B ≤ P)
    (lo : P * 2^v ≤ H * 3^s) (hi : H * 3^s < (P+1) * 2^v) :
    0 ≤ s*slope - v - center H P ∧ s*slope - v - center H P ≤ 2/(B:ℝ) := by
  have posP : (0:ℝ) < P := by exact_mod_cast hB.trans_le hP
  have posB : (0:ℝ) < B := by exact_mod_cast hB
  have posH : (0:ℝ) < H := by exact_mod_cast hH
  have lo' := Real.log_le_log (x := P * (2:ℝ)^v) (y := H * (3:ℝ)^s)
    (by positivity) (by exact_mod_cast lo)
  have hi' := Real.log_le_log (x := H * (3:ℝ)^s) (y := ((P:ℝ)+1) * 2^v)
    (by positivity) (by exact_mod_cast hi.le)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow, log_pow] at lo' hi'
  have cap : Real.log ((P:ℝ)+1) - Real.log P ≤ 1/(B:ℝ) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    rw [add_div,div_self posP.ne',add_comm,add_sub_cancel_right]
    exact one_div_le_one_div_of_le posB (by exact_mod_cast hP)
  have half : (1:ℝ) ≤ 2 * log 2 := by
    have lower := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at lower
    linarith
  have scaled : (s*slope - v - center H P) * log 2 =
      s * log 3 - v * log 2 - (log P - log H) := by
    unfold slope center
    rw [sub_mul,sub_mul,mul_assoc,div_mul_cancel₀ _ log_two_pos.ne',
        div_mul_cancel₀ _ log_two_pos.ne']
  constructor
  · apply nonneg_of_mul_nonneg_left _ log_two_pos
    rw [scaled]
    linarith
  · apply (mul_le_mul_iff_left₀ log_two_pos).mp
    rw [scaled,div_mul_eq_mul_div]
    exact le_trans (by linarith : _ ≤ 1/(B:ℝ)) (div_le_div_of_nonneg_right half posB.le)

/-- Replacing the slope by p/Q moves the scaled coordinate by less than two. -/
private theorem grid_error {r : ℚ} {s : ℕ} (hr : |slope - r| < 1 / (r.den : ℝ)^2)
    (hs : s < 2*r.den) :
    |(s:ℝ) * (slope * r.den - r.num)| < 2 := by
  have hQ : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  rw [show slope * r.den - (r.num : ℝ) = (slope - r) * r.den by
        rw [sub_mul,Rat.cast_def, div_mul_cancel₀ _ hQ.ne'],
      abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ s),abs_of_pos hQ]
  have hs' : (s:ℝ) < 2*r.den := by exact_mod_cast hs
  calc
    _ ≤ (s:ℝ) * ((1 / (r.den:ℝ)^2) * r.den) := by gcongr
    _ < (2 * (r.den:ℝ)) * ((1 / (r.den:ℝ)^2) * r.den) := by gcongr
    _ = 2 := by field_simp


private def grid (r : ℚ) (s v : ℕ) : ℤ := s*r.num - (v:ℤ)*r.den

private theorem grid_in_interval {r : ℚ} {H B P s v : ℕ}
    (hr : |slope - r| < 1 / (r.den : ℝ)^2)
    (hH : 0 < H) (hB : 0 < B) (hP : B ≤ P)
    (hs : s < 2*r.den) (lo : P * 2^v ≤ H * 3^s) (hi : H * 3^s < (P+1) * 2^v) :
    grid r s v ∈ Finset.Icc (⌊r.den * center H P⌋ - 2)
                            (⌊r.den * center H P⌋ + 2*(↑(r.den / B : ℕ):ℤ) + 5) := by
  have hQ : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have posB : (0:ℝ) < B := by exact_mod_cast hB
  have hdiv : (r.den : ℝ) < B * ((↑(r.den / B : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ r.den hB
  have cap : 2/(B:ℝ) * r.den ≤ 2 * (↑(r.den / B : ℕ) : ℝ) + 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ posB]
    linarith
  have ⟨lower,upper⟩ := bin hH hB hP lo hi
  have ⟨err₁,err₂⟩ := abs_lt.mp (grid_error hr hs)
  have base := Int.floor_le ((r.den:ℝ) * center H P)
  have near := Int.lt_floor_add_one ((r.den:ℝ) * center H P)
  have below := mul_nonneg lower hQ.le
  have above := (mul_le_mul_of_nonneg_right upper hQ.le).trans cap
  apply Finset.mem_Icc.mpr
  unfold grid
  constructor
  · have h : (↑⌊(r.den:ℝ) * center H P⌋:ℝ) - 2 ≤ s*(r.num:ℝ) - v*(r.den:ℝ) := by
      linarith
    exact_mod_cast h
  · have h : s*(r.num:ℝ) - v*(r.den:ℝ) ≤
        (↑⌊(r.den:ℝ) * center H P⌋:ℝ) + 2*(↑(r.den / B : ℕ):ℝ) + 5 := by
      linarith
    apply (Int.cast_le (R:=ℝ)).mp
    push_cast
    exact h

private theorem grid_unique {r : ℚ} {i j v w : ℕ}
    (hi : i < 2*r.den) (hj : j < 2*r.den) (half : decide (i < r.den) = decide (j < r.den))
    (eq : grid r i v = grid r j w) : i = j := by
  have div : (r.den:ℤ) ∣ r.num * ((i:ℤ) - j) := by
    refine ⟨(v:ℤ)-w,?_⟩
    unfold grid at eq
    linarith
  have gap := r.isCoprime_num_den.symm.dvd_of_dvd_mul_left div
  have small : ((i:ℤ)-j).natAbs < (r.den:ℤ).natAbs := by
    by_cases left : i < r.den
    · have : j < r.den := of_decide_eq_true (half.symm.trans (decide_eq_true left))
      omega
    · have : ¬j < r.den := of_decide_eq_false (half.symm.trans (decide_eq_false left))
      omega
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs gap small
  omega

/-- For arbitrarily large Q, a prescribed leading block P ≥ B occurs
at most 32 Q/B times among H·3^s, s < 2Q. The same Q works for every
positive H and every 1 ≤ B ≤ Q. -/
theorem spacing (N : ℕ) :
    ∃ Q : ℕ, N ≤ Q ∧ 0 < Q ∧ ∀ (H B P : ℕ), 0 < H → 0 < B → B ≤ Q → B ≤ P →
      ∀ S : Finset ℕ, (∀ s ∈ S, s < 2*Q ∧
        ∃ v : ℕ, P * 2^v ≤ H * 3^s ∧ H * 3^s < (P+1)*2^v) → S.card * B ≤ 32 * Q := by
  obtain ⟨r,hN,hr⟩ := good_grid N
  refine ⟨r.den,hN,r.den_pos,?_⟩
  intro H B P hH hB hBQ hP S hS
  have hex (s : ℕ) : ∃ v : ℕ, s ∈ S →
      P * 2^v ≤ H * 3^s ∧ H * 3^s < (P+1)*2^v := by
    by_cases hs : s ∈ S
    · obtain ⟨v,h⟩ := (hS s hs).2
      exact ⟨v,fun _ => h⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  let v (s : ℕ) := Classical.choose (hex s)
  let f (s : ℕ) := (decide (s < r.den), grid r s (v s))
  let a := ⌊r.den * center H P⌋
  let bins := Finset.Icc (a-2) (a + 2*(↑(r.den / B : ℕ):ℤ) + 5)
  have image : Set.MapsTo f ↑S ↑((Finset.univ : Finset Bool) ×ˢ bins) := by
    intro s hs
    have good := Classical.choose_spec (hex s) hs
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
      grid_in_interval hr hH hB hP (hS s hs).1 good.1 good.2⟩
  have inj : Set.InjOn f ↑S := by
    intro i hi j hj eq
    exact grid_unique (hS i hi).1 (hS j hj).1 (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  have bound := Finset.card_le_card_of_injOn f image inj
  have size : (Finset.univ : Finset Bool).card = 2 := by decide
  unfold bins at bound
  rw [Finset.card_product,size,Int.card_Icc] at bound
  have cap : S.card ≤ 4*(r.den / B) + 16 := by omega
  have scaled := Nat.mul_le_mul_right B cap
  rw [Nat.add_mul,Nat.mul_assoc] at scaled
  have := Nat.div_mul_le_self r.den B
  omega

end SmallMachineRank.Low
