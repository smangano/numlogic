import SmallMachineRankConfinedRate
import SmallMachineRankEntropySlope
import SmallMachineRankRescale

/-!
# The entropy obstruction for scans recomputed at every tick

A survivor built for c n extra ticks may need (1+c)n bits at the
start of a later scan. The necessary budget fraction is therefore
c/(1+c). We can take the endpoint by continuity of the lower bound.
-/
namespace SmallMachineRank.Entropy.Lookahead
open Real Filter Topology SmallMachineRegular

private theorem move_right {c r : ℝ} (hc : 0 ≤ c) (hp : (1+c)*freq < 1)
    (hr : r < rate c) :
    ∃ x : ℝ, c < x ∧ (1+x)*freq < 1 ∧ r < rate x := by
  have hi : ∀ᶠ x : ℝ in 𝓝[>] c, (1+x)*freq < 1 := by
    have co : ContinuousWithinAt (fun x : ℝ => (1+x)*freq) (Set.Ioi c) c := by fun_prop
    exact co (Iio_mem_nhds hp)
  have lo : ∀ᶠ x : ℝ in 𝓝[>] c, r < rate x :=
    (rate_continuous hc hp).continuousWithinAt (Ioi_mem_nhds hr)
  have right : ∀ᶠ x : ℝ in 𝓝[>] c, c < x := self_mem_nhdsWithin
  exact (right.and (hi.and lo)).exists

/-- A nondecreasing budget achieving a rate strictly below the curve
must exceed the corresponding fraction at every sufficiently large
width. There is no restriction on the size of its individual jumps. -/
theorem scan_floor {c r : ℝ} (hc : 0 ≤ c) (hp : (1+c)*freq < 1)
    (hr : r < rate c) {b : ℕ → ℕ} (mono : Monotone b) {cut : ℕ}
    (upper : ∃ U : ℕ, ∀ n ≥ U, score (order b) cut n ≤ (n:ℝ)*r) :
    ∃ V : ℕ, ∀ w ≥ V, c/(1+c) * (w:ℝ) < b w := by
  obtain ⟨x,cx,valid,gap⟩ := move_right hc hp hr
  have px := hc.trans_lt cx
  have larger : c/(1+c) < x/(1+x) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine budget_rescale mono px ?_ larger
  intro γ pg
  obtain ⟨U,up⟩ := upper
  obtain ⟨V,lower⟩ := confined_rate px.le valid gap cut pg
  refine ⟨max U V,?_⟩
  intro n hn
  obtain ⟨D,size,many⟩ := lower n (by omega)
  refine ⟨D,size,?_⟩
  by_contra! cheap
  have cap : b (n+D) ≤ ⌈x*n⌉₊ := by exact_mod_cast cheap.trans (Nat.le_ceil _)
  have incl := confined_miss (cut:=cut) mono (Nat.add_le_add_left cap n)
  exact many.not_ge ((log_count_mono incl).trans (up n (by omega)))

/-- For every D strictly above the initial slope, a sufficiently small
fixed saving ε requires a scan fraction exceeding ε/D. -/
theorem small_saving_floor {D : ℝ} (hd : lossSlope < D) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ b : ℕ → ℕ, Monotone b → ∀ cut : ℕ,
      (∃ U : ℕ, ∀ n ≥ U, score (order b) cut n ≤ (n:ℝ)*(exponent-ε)) →
      ∃ V : ℕ, ∀ w ≥ V, ε/D * (w:ℝ) < b w := by
  obtain ⟨ε₀,pos,choose⟩ := small_saving hd
  refine ⟨ε₀,pos,?_⟩
  intro ε pe small b mono cut upper
  obtain ⟨c,hc,hp,hr,frac⟩ := choose ε pe small
  obtain ⟨V,floor⟩ := scan_floor hc.le hp hr mono upper
  exact ⟨V,fun w hw => lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right frac.le (Nat.cast_nonneg w)) (floor w hw)⟩

/-- More than the monotone case: even a wildly varying budget bounded
above by this slope plus a fixed rounding cost has the lower exponent
at every large width. -/
theorem scan_curve {c r : ℝ} (hc : 0 ≤ c) (hp : (1+c)*freq < 1)
    (hr : r < rate c) {b : ℕ → ℕ} {C : ℝ}
    (cap : ∃ U : ℕ, ∀ w ≥ U, (b w:ℝ) ≤ c/(1+c) * w + C) (cut : ℕ) :
    ∃ V : ℕ, ∀ n ≥ V, (n:ℝ)*r < score (order b) cut n := by
  obtain ⟨x,cx,valid,gap⟩ := move_right hc hp hr
  have px := hc.trans_lt cx
  let γ := (x-c)/(1+c)
  have pg : 0 < γ := div_pos (sub_pos.mpr cx) (by positivity)
  have slack : 0 < x - c/(1+c)*(1+x+γ) := by
    have e : (1+c)*γ = x-c := mul_div_cancel₀ _ (by positivity)
    rw [sub_pos,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨U,up⟩ := cap
  obtain ⟨V,lower⟩ := confined_rate px.le valid gap cut pg
  obtain ⟨W,big⟩ := exists_nat_gt (C / (x - c/(1+c)*(1+x+γ)))
  refine ⟨U+V+W,?_⟩
  intro n hn
  obtain ⟨D,size,many⟩ := lower n (by omega)
  have absorb := (div_le_iff₀ slack).mp (big.le.trans (Nat.cast_le.mpr (by omega : W ≤ n)))
  refine many.trans_le (log_count_mono ?_)
  intro y hy
  obtain ⟨surv,lim⟩ := mem_confined.mp hy
  obtain ⟨len,pos,safe⟩ := mem_survivors.mp surv
  refine window_miss (m:=⌈x*n⌉₊) len pos ?_ safe
  intro i hi
  have early := width_mono (safe i (by omega))
  have bound := up _ (show U ≤ width (Nat.repeat (SmallMachineFiveArithmetic.rule false) i y) by omega)
  have wide := Nat.cast_le (α:=ℝ) |>.mpr (lim i hi)
  rw [Nat.cast_add] at wide
  have cmp := mul_le_mul_of_nonneg_left (wide.trans (show (n:ℝ)+D ≤ (1+x+γ)*n by linarith))
    (by positivity : 0 ≤ c/(1+c))
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  linarith

/-! ### An explicit scan of one tick per ten bits

Round the odd frequency up to 333/475. Then an integer power comparison
gives a strict lower bound of 418/475 = 0.88 on its binary entropy. -/

private theorem tenth_weight : (1 + (1:ℝ)/9)*freq < 333/475 := by
  have h := log_lt_log (by positivity : (0:ℝ) < 2^4750)
    (show (2:ℝ)^4750 < 3^2997 by
      exact_mod_cast (show (2:ℕ)^4750 < 3^2997 by decide +kernel))
  rw [log_pow, log_pow] at h
  norm_num at h
  rw [freq, ← mul_div_assoc, div_lt_iff₀ (log_pos (by norm_num : (1:ℝ) < 3))]
  linarith

theorem tenth_rate : 0.88 < rate (1/9) := by
  let b := (333:ℝ)/475/freq-1
  have eq : (1+b)*freq = 333/475 := by
    unfold b
    rw [add_sub_cancel, div_mul_cancel₀ _ freq_pos.ne']
  have lt : (1:ℝ)/9 < b := by
    apply lt_of_mul_lt_mul_right _ freq_pos.le
    linarith [tenth_weight]
  apply lt_trans _ (rate_strict (by norm_num) lt (by rw [eq]; norm_num))
  have h := log_lt_log (by positivity : (0:ℝ) < 2^418*333^333*142^142)
    (show (2:ℝ)^418*333^333*142^142 < 475^475 by
      exact_mod_cast (show (2:ℕ)^418*333^333*142^142 < 475^475 by decide +kernel))
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow] at h
  rw [rate, eq, show (1:ℝ)-333/475 = 142/475 by norm_num,
    log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num),
    lt_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  norm_num at h
  linarith

/-- Any fixed rounding allowance is permitted, including rounding up. -/
theorem tenth_scan {b : ℕ → ℕ} {C : ℝ}
    (cap : ∃ U : ℕ, ∀ w ≥ U, (b w:ℝ) ≤ (w:ℝ)/10 + C) (cut : ℕ) :
    ∃ V : ℕ, ∀ n ≥ V, (n:ℝ)*0.88 < score (order b) cut n := by
  apply scan_curve (by norm_num) (by linarith [tenth_weight]) tenth_rate (C:=C) _ cut
  obtain ⟨U,h⟩ := cap
  exact ⟨U,fun w hw => by linarith [h w hw]⟩

end SmallMachineRank.Entropy.Lookahead
