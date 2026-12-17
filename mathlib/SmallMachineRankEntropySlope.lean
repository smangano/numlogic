import SmallMachineRankEntropyRate
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Local slope of the ballot lower bound

The derivative concerns the entropy of a prescribed family of words.
No differentiability or even existence of a limiting survival rate is assumed.
-/
namespace SmallMachineRank.Entropy
open Real Filter Topology

private theorem d_mul_log {f : ℝ → ℝ} {a c : ℝ}
    (hd : HasDerivAt f a c) (hp : 0 < f c) :
    HasDerivAt (fun x => f x * log (f x)) (a * (log (f c) + 1)) c := by
  convert hd.mul (hd.log hp.ne') using 1
  field_simp

theorem rate_deriv {c : ℝ} (hc : 0 ≤ c) (hp : (1+c)*freq < 1) :
    HasDerivAt rate (-(freq * log (((1+c)*freq)/(1-(1+c)*freq)) / log 2)) c := by
  have fp := freq_pos
  have p : 0 < (1+c)*freq := by positivity
  have q := sub_pos.mpr hp
  have hd : HasDerivAt (fun x : ℝ => (1+x)*freq) freq c := by
    simpa using ((hasDerivAt_id' c).const_add 1).mul_const freq
  have left := d_mul_log hd p
  have right := d_mul_log (hd.const_sub 1) q
  convert (left.add right).neg.div_const (log 2) using 1
  rw [log_div p.ne' q.ne']
  ring

theorem rate_continuous {c : ℝ} (hc : 0 ≤ c) (hp : (1+c)*freq < 1) :
    ContinuousAt rate c := (rate_deriv hc hp).continuousAt

/-- Strictly decreasing throughout the range in which the prescribed
density of odd ticks is below one. -/
theorem rate_strict {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : (1+b)*freq < 1) :
    rate b < rate a := by
  have range (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 ≤ x ∧ (1+x)*freq < 1 :=
    ⟨ha.trans hx.1, lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (by linarith [hx.2]) freq_pos.le) hb⟩
  have dec : StrictAntiOn rate (Set.Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a b)
    · intro x hx
      obtain ⟨lo,hi⟩ := range x hx
      exact (rate_continuous lo hi).continuousWithinAt
    · intro x hx
      obtain ⟨lo,hi⟩ := range x (interior_subset hx)
      rw [(rate_deriv lo hi).deriv]
      have lift : freq ≤ (1+x)*freq :=
        le_mul_of_one_le_left freq_pos.le (by linarith)
      have ratio : 1 < (1+x)*freq / (1-(1+x)*freq) :=
        (lt_div_iff₀ (sub_pos.mpr hi)).mpr (by linarith [freq_gt])
      exact neg_neg_of_pos (div_pos (mul_pos freq_pos (log_pos ratio)) (log_pos (by norm_num)))
  exact dec ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab

/-- The initial loss in the exponent per extra numerical tick. -/
noncomputable def lossSlope : ℝ := freq * log (freq/(1-freq)) / log 2

theorem rate_deriv_zero : HasDerivAt rate (-lossSlope) 0 := by
  simpa [lossSlope] using rate_deriv (c := 0) le_rfl (by simpa using freq_lt)

theorem rate_loss_limit :
    Tendsto (fun c : ℝ => (exponent - rate c) / c) (𝓝[≠] 0) (𝓝 lossSlope) := by
  have h := rate_deriv_zero.tendsto_slope.neg
  rw [slope_fun_def_field] at h
  simpa only [sub_zero,rate_zero,← neg_div,neg_sub,neg_neg] using h

/-- Replacing c by the scan fraction c/(1+c) in the denominator
leaves the initial slope unchanged. -/
theorem rate_scan_limit :
    Tendsto (fun c : ℝ => (exponent - rate c) / (c/(1+c))) (𝓝[≠] 0) (𝓝 lossSlope) := by
  have cont : ContinuousAt (fun c : ℝ => 1+c) 0 := by fun_prop
  have h := rate_loss_limit.mul (cont.tendsto.mono_left (nhdsWithin_le_nhds))
  simpa only [div_div_eq_mul_div, div_mul_eq_mul_div, add_zero, mul_one] using h

set_option exponentiation.threshold 600 in
/-- Certify the decimal interval by comparing integer powers.
Since lossSlope equals log₃(freq/(1−freq)), rational brackets for
freq give rational brackets for the logarithm's argument. -/
theorem lossSlope_bounds : 0.488 < lossSlope ∧ lossSlope < 0.4881 := by
  have l₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have l₃ := log_pos (by norm_num : (1:ℝ) < 3)
  have left : (200:ℝ) < 317*freq := by
    have h := log_lt_log (by positivity : (0:ℝ) < 3^200)
      (show (3:ℝ)^200 < 2^317 by norm_num)
    rw [log_pow,log_pow] at h
    norm_num at h
    rwa [freq,← mul_div_assoc,lt_div_iff₀ l₃]
  have right : (569:ℝ)*freq < 359 := by
    have h := log_lt_log (by positivity : (0:ℝ) < 2^569)
      (show (2:ℝ)^569 < 3^359 by norm_num)
    rw [log_pow,log_pow] at h
    norm_num at h
    rwa [freq,← mul_div_assoc,div_lt_iff₀ l₃]
  have small : (200:ℝ)/117 < freq/(1-freq) :=
    (lt_div_iff₀ (sub_pos.mpr freq_lt)).mpr (by linarith)
  have large : freq/(1-freq) ≤ (359:ℝ)/210 :=
    (div_le_iff₀ (sub_pos.mpr freq_lt)).mpr (by linarith)
  have lo := log_lt_log (by positivity : (0:ℝ) < 3^61)
    (show (3:ℝ)^61 < (200/117)^125 by norm_num)
  have hi := log_lt_log (by positivity : (0:ℝ) < (359/210)^84)
    (show (359/210:ℝ)^84 < 3^41 by norm_num)
  rw [log_pow,log_pow] at lo hi
  norm_num at lo hi
  have eq : lossSlope = log (freq/(1-freq))/log 3 := by
    unfold lossSlope freq
    field_simp
  rw [eq,lt_div_iff₀ l₃,div_lt_iff₀ l₃]
  constructor
  · linarith [log_lt_log (by norm_num) small]
  · linarith [log_le_log (div_pos freq_pos (sub_pos.mpr freq_lt)) large]

/-- Convert the local slope to a strict scan-fraction bound for all
sufficiently small positive savings. The denominator D has slack. -/
theorem small_saving {D : ℝ} (hd : lossSlope < D) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ c : ℝ, 0 < c ∧ (1+c)*freq < 1 ∧ exponent - ε < rate c ∧ ε/D < c/(1+c) := by
  obtain ⟨C,lo,hi⟩ := exists_between hd
  have cp : 0 < C := by linarith [lossSlope_bounds.1]
  have density : ContinuousAt (fun c : ℝ => (1+c)*freq) 0 := by fun_prop
  have close : ∀ᶠ c : ℝ in 𝓝[>] 0, (exponent-rate c)/c < C ∧ (1+c)*freq < 1 :=
    ((rate_loss_limit.mono_left (nhdsGT_le_nhdsNE _)).eventually_lt_const lo).and
      ((density.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by simpa using freq_lt))
  obtain ⟨u,hu,bound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp close
  refine ⟨min (u*C) (D-C),lt_min (mul_pos hu cp) (sub_pos.mpr hi),?_⟩
  intro ε pos small
  obtain ⟨small₁,small₂⟩ := lt_min_iff.mp small
  let c := ε/C
  have hp : 0 < c := div_pos pos cp
  have eq : C*c = ε := mul_div_cancel₀ _ cp.ne'
  have good : (exponent-rate c)/c < C ∧ (1+c)*freq < 1 :=
    bound ⟨hp,(div_lt_iff₀ cp).mpr small₁⟩
  refine ⟨c,hp,good.2,?_,?_⟩
  · linarith [(div_lt_iff₀ hp).mp good.1]
  · rw [div_lt_div_iff₀ (cp.trans hi) (by positivity)]
    linarith [mul_lt_mul_of_pos_right small₂ hp]

end SmallMachineRank.Entropy
