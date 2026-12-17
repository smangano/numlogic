import SmallMachineRankStopping

/-!
# Conditional separation by a linear forward scan

Only the ordinary stopping-time estimate is an external premise. All
rounding, changes of scale, and comparisons with the finite-state
optimum are internal to this development.
-/
namespace SmallMachineRank.Entropy.Stopping
open SmallMachineRegular SmallMachineFiveArithmetic Real Lookahead

/-- Upper exponent for one specified comparison, in bits per input bit. -/
def AtMost (Q : Rel) (cut : ℕ) (r : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ U : ℕ, ∀ n ≥ U, score Q cut n ≤ (n:ℝ)*(r+η)

/-- The same n external comparisons inspect at least n + b(n) steps. -/
theorem scan_upper {α ε : ℝ} (ha : 0 < α) (ha' : α ≤ 1) (bound : Bound α ε)
    {b : ℕ → ℕ} (mono : Monotone b) (short : ∀ n, b n ≤ n)
    (enough : ∀ n : ℕ, (n:ℝ) ≤ ((n+b n:ℕ):ℝ)*α) (cut : ℕ) :
    AtMost (order b) cut (exponent - ε/α) := by
  intro η pos
  obtain ⟨U,upper⟩ := long_upper ha ha' bound cut η pos
  refine ⟨U,fun n hn => le_trans (log_count_mono ?_) (upper n hn _ (enough n))⟩
  intro x hx
  obtain ⟨size,above,_⟩ := mem_failures.mp hx
  exact mem_survivors.mpr ⟨size,above 0 (Nat.zero_le _),window_cover mono short hx⟩

/-- Any strict improvement separates this order from every fixed regular
competitor, with a linear gap in log counts in every sufficiently late
bounded band. The band's length may depend on the competitor. -/
theorem band_gap {Q S : Rel} {cut : ℕ} {r : ℝ} (upper : AtMost Q cut r)
    (lt : r < exponent) (reg : Regular S) (tr : Trans S) (wf : WellFounded (Edge S)) :
    ∃ C U : ℕ, ∀ T ≥ U, ∃ n : ℕ, T ≤ n ∧ n ≤ T+C ∧
      score Q cut n + (n:ℝ)*((exponent-r)/2) ≤ score S cut n := by
  have pos : 0 < (exponent-r)/4 := by linarith
  obtain ⟨U,up⟩ := upper _ pos
  obtain ⟨C,lower⟩ := lower_exponent reg tr wf cut
  obtain ⟨V,lo⟩ := lower _ pos
  refine ⟨C,max U V,?_⟩
  intro T ht
  obtain ⟨n,left,right,many⟩ := lo T (by omega)
  refine ⟨n,left,right,?_⟩
  linarith [up n (by omega)]

/-- Round 341 n / 659 up using only natural arithmetic. -/
def budget (n : ℕ) : ℕ := (341*n+658)/659

/-- Exactly the qualitative numerical conclusion to be supplied by the
external m1_sigma theorem after its number-theoretic hypothesis. -/
def Estimate : Prop :=
  ∀ α : ℝ, 1/2 < α → α ≤ 0.659 → ∃ ε : ℝ, 0 < ε ∧ Bound α ε

/-- A fixed executable comparison, for all widths and all cutoffs.
The rate is strictly smaller than the least achievable finite-state
rate. No bound on the running time of arbitrary programs is asserted. -/
theorem separation (h : Estimate) :
    Trans (order budget) ∧ WellFounded (Edge (order budget)) ∧
    ∃ r : ℝ, r < exponent ∧ ∀ cut, AtMost (order budget) cut r ∧ ¬ Achievable cut r := by
  obtain ⟨ε,pos,est⟩ := h 0.659 (by norm_num) le_rfl
  have lt : exponent - ε/0.659 < exponent := sub_lt_self _ (by positivity)
  refine ⟨order_trans _,order_wf _,_,lt,?_⟩
  intro cut
  refine ⟨scan_upper (by norm_num) (by norm_num) est ?_ ?_ ?_ cut,?_⟩
  · intro a b hab
    unfold budget
    omega
  · intro n
    unfold budget
    omega
  · intro n
    have aux : 1000*n ≤ 659*(n+budget n) := by unfold budget; omega
    have cmp : 1000*(n:ℝ) ≤ 659*((n+budget n:ℕ):ℝ) := by exact_mod_cast aux
    linarith
  · exact fun hR => lt.not_ge ((optimal cut).2 hR)

/-- Explicit r6 estimate at alpha = 3/5, allowing the original full scan. -/
theorem full_scan (h : Bound 0.6 535e-16) (cut : ℕ) :
    AtMost R cut (exponent - 535e-16/0.6) := by
  refine scan_upper (by norm_num) (by norm_num) h (b:=id) monotone_id
    (fun _ => le_rfl) ?_ cut
  intro n
  simp only [id_eq,Nat.cast_add]
  linarith [Nat.cast_nonneg (α:=ℝ) n]

end SmallMachineRank.Entropy.Stopping
