import SmallMachineRankSublinear
import SmallMachineRankLookaheadWindow

/-!
# Limits of sublinear lookahead

A seed surviving numerically through n tests keeps width at least n
and can grow to at most 2n bits during those tests. Even a highly
irregular sublinear scan budget stays sublinear when maximized over
that whole interval. This gives the sharp exponent at every large width.
-/
namespace SmallMachineRank.Entropy.Lookahead
open SmallMachineRegular SmallMachineFiveArithmetic

/-- Largest scan budget on the widths a numerical survivor can visit. -/
def windowMax (b : ℕ → ℕ) (n : ℕ) : ℕ := (Finset.Icc n (2*n)).sup b

theorem windowMax_sublinear {b : ℕ → ℕ} (hb : Sublinear b) :
    Sublinear (windowMax b) := by
  intro ε pos
  obtain ⟨U,bound⟩ := hb (ε/2) (by positivity)
  refine ⟨U,?_⟩
  intro n hn
  obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc n (2*n))
    ⟨n, Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩ b
  obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hi
  rw [windowMax,eq]
  have hi' : (i:ℝ) ≤ 2*n := by exact_mod_cast up
  exact (bound i (hn.trans lo)).trans (by linarith [mul_le_mul_of_nonneg_right hi' pos.le])

/-- Surviving the longest possible inspected horizon suffices even for a
scan budget with jumps between consecutive widths. -/
theorem survivors_miss (b : ℕ → ℕ) (cut n : ℕ) :
    survivors cut n (n+windowMax b n) ⊆ failures (order b) cut n := by
  intro x hx
  obtain ⟨size,hc,safe⟩ := mem_survivors.mp hx
  refine window_miss size hc ?_ safe
  intro i hi
  have lo := width_mono (safe i (by omega))
  have up := width_ceiling collatz_unit x i
  exact Finset.le_sup (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)

/-- Once the initial window fits within the n tests, every failure is
a numerical survivor through n. -/
theorem miss_survives {b : ℕ → ℕ} {cut n : ℕ} (short : b n ≤ n) :
    failures (order b) cut n ⊆ survivors cut n n := by
  intro x hx
  obtain ⟨size,above,_⟩ := mem_failures.mp hx
  exact mem_survivors.mpr ⟨size,above 0 (Nat.zero_le _),
    fun j hj => window_safe_at short hx j hj 0 (Nat.zero_le _)⟩

/-- No monotonicity or one-bit extension hypothesis on b is needed. -/
theorem sublinear_exact {b : ℕ → ℕ} (hb : Sublinear b) (cut : ℕ)
    (ε : ℝ) (pos : 0 < ε) :
    ∃ U : ℕ, ∀ n ≥ U, (n:ℝ)*(exponent-ε) ≤ score (order b) cut n ∧
      score (order b) cut n ≤ (n:ℝ)*(exponent+ε) := by
  obtain ⟨A,lower⟩ := survivor_lower cut (windowMax_sublinear hb) ε pos
  obtain ⟨B,upper⟩ := survivor_upper cut (fun _ => 0) ε pos
  obtain ⟨C,bounded⟩ := hb 1 (by norm_num)
  refine ⟨A+B+C,?_⟩
  intro n hn
  have short : b n ≤ n := by
    have h := bounded n (by omega)
    rw [mul_one] at h
    exact_mod_cast h
  exact ⟨(lower n (by omega)).trans (log_count_mono (survivors_miss b cut n)),
    (log_count_mono (miss_survives short)).trans (upper n (by omega))⟩

/-- A sublinear scan can attain no strictly smaller upper exponent. -/
theorem sublinear_minimal {b : ℕ → ℕ} (hb : Sublinear b) (cut : ℕ) {r : ℝ}
    (upper : ∀ ε : ℝ, 0 < ε → ∃ U : ℕ, ∀ n ≥ U, score (order b) cut n ≤ (n:ℝ)*(r+ε)) :
    exponent ≤ r := by
  by_contra! lt
  let ε := (exponent-r)/3
  have pos : 0 < ε := by unfold ε; linarith
  obtain ⟨U,bound⟩ := upper ε pos
  obtain ⟨V,exact_rate⟩ := sublinear_exact hb cut ε pos
  let n := U+V+1
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by unfold n; omega)
  have lower := (exact_rate n (by unfold n; omega)).1
  have cmp := le_of_mul_le_mul_left (lower.trans (bound n (by unfold n; omega))) np
  unfold ε at cmp
  linarith

open Real

/-- A positive rate saving requires a proportional scan somewhere in
each doubling interval. The constant comes from the ballot cost and
the range in which the adjacent binomial ratio is bounded by three. -/
private theorem linear_max {b : ℕ → ℕ} {cut : ℕ} {ε : ℝ} (pos : 0 < ε)
    (upper : ∃ U : ℕ, ∀ n ≥ U, score (order b) cut n ≤ (n:ℝ)*(exponent-ε)) :
    ∃ U : ℕ, ∀ n ≥ U, (n:ℝ)*min (1/16) (ε*log 2/2/log 3) ≤ windowMax b n := by
  have l₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have l₃ := log_pos (by norm_num : (1:ℝ) < 3)
  obtain ⟨A,bound⟩ := upper
  obtain ⟨B,cost⟩ := log_allowance 7 (ε*log 2/2) (by positivity)
  refine ⟨A+B+width cut+34,?_⟩
  intro n hn
  by_cases room : 8*windowMax b n + 17 ≤ n
  · refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg n)) ?_
    have estimate := survivor_log (cut:=cut) (by omega) room
    have logs := cost n (by omega)
    norm_num at logs
    have up := (log_count_mono (survivors_miss b cut n)).trans (bound n (by omega))
    unfold exponent at up
    rw [div_le_iff₀ l₂,mul_assoc,sub_mul,div_mul_cancel₀ _ l₂.ne'] at up
    rw [← mul_div_assoc,div_le_iff₀ l₃]
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg n)) ?_
    have ge : (n:ℝ) ≤ 16 * (windowMax b n:ℝ) := by
      exact_mod_cast (show n ≤ 16*windowMax b n by omega)
    linarith

/-- Even a nonmonotone scan must reach a positive fraction of the
width in every sufficiently late doubling interval. -/
theorem linear_band {b : ℕ → ℕ} {cut : ℕ} {ε : ℝ} (pos : 0 < ε)
    (upper : ∃ U : ℕ, ∀ n ≥ U, score (order b) cut n ≤ (n:ℝ)*(exponent-ε)) :
    ∃ U : ℕ, ∀ n ≥ U, ∃ w : ℕ, n ≤ w ∧ w ≤ 2*n ∧
      (w:ℝ)*(min (1/16) (ε*log 2/2/log 3)/2) ≤ b w := by
  obtain ⟨U,bound⟩ := linear_max pos upper
  refine ⟨U,?_⟩
  intro n hn
  obtain ⟨w,hw,eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc n (2*n))
    ⟨n,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩ b
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hw
  refine ⟨w,lo,hi,?_⟩
  have low := bound n hn
  rw [windowMax,eq] at low
  have hi' : (w:ℝ) ≤ 2*n := by exact_mod_cast hi
  have c : 0 ≤ min (1/16) (ε*log 2/2/log 3) := by
    have := log_pos (by norm_num : (1:ℝ) < 2)
    have := log_pos (by norm_num : (1:ℝ) < 3)
    positivity
  linarith [mul_le_mul_of_nonneg_right hi' c]

/-- For a nondecreasing budget the linear floor holds at every
sufficiently large width, including the odd widths. -/
theorem linear_floor {b : ℕ → ℕ} {cut : ℕ} {ε : ℝ} (pos : 0 < ε) (mono : Monotone b)
    (upper : ∃ U : ℕ, ∀ n ≥ U, score (order b) cut n ≤ (n:ℝ)*(exponent-ε)) :
    ∃ U : ℕ, ∀ n ≥ U, (n:ℝ)*(min (1/16) (ε*log 2/2/log 3)/3) ≤ b n := by
  obtain ⟨U,bound⟩ := linear_max pos upper
  refine ⟨2*U+2,?_⟩
  intro n hn
  have cap : windowMax b (n/2) ≤ b n := by
    apply Finset.sup_le
    intro i hi
    have := (Finset.mem_Icc.mp hi).2
    exact mono (by omega)
  have low := (bound (n/2) (by omega)).trans (Nat.cast_le.mpr cap)
  have wide : (n:ℝ) ≤ 3*((n/2:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 3*(n/2) by omega)
  have c : 0 ≤ min (1/16) (ε*log 2/2/log 3) := by
    have := log_pos (by norm_num : (1:ℝ) < 2)
    have := log_pos (by norm_num : (1:ℝ) < 3)
    positivity
  linarith [mul_le_mul_of_nonneg_right wide c]

end SmallMachineRank.Entropy.Lookahead
