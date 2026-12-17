import SmallMachineRankOptimal

/-!
# From the seed width to the width at which the budget is evaluated

If a monotone budget must exceed c n by width (1+c+γ)n for every
γ > 0, it eventually exceeds β w at every width w for each β < c/(1+c).
-/
namespace SmallMachineRank.Entropy

theorem budget_rescale {b : ℕ → ℕ} (mono : Monotone b) {c : ℝ} (hc : 0 < c)
    (bound : ∀ γ : ℝ, 0 < γ → ∃ U : ℕ, ∀ n ≥ U, ∃ D : ℕ,
      (D:ℝ) ≤ (c+γ)*n ∧ c*(n:ℝ) < b (n+D))
    {β : ℝ} (hb : β < c / (1+c)) :
    ∃ V : ℕ, ∀ w ≥ V, β * (w:ℝ) < b w := by
  rcases lt_or_ge 0 β with positive | nonpos
  · have slack := sub_pos.mpr ((lt_div_iff₀ (by positivity : 0 < 1+c)).mp hb)
    let γ := (c-β*(1+c))/(2*β)
    have pg : 0 < γ := by unfold γ; positivity
    let m := 1+c+γ
    have pm : 0 < m := by unfold m; positivity
    have scale : β*(m+γ) = c := by
      unfold m γ
      field_simp
      ring
    obtain ⟨U,large⟩ := bound γ pg
    obtain ⟨N,rounding⟩ := exists_nat_gt (m/γ)
    obtain ⟨V,start⟩ := exists_nat_gt (((max U N : ℕ):ℝ)*m)
    refine ⟨V,?_⟩
    intro w hw
    let n := ⌊(w:ℝ)/m⌋₊
    have late : max U N ≤ n :=
      Nat.le_floor ((le_div_iff₀ pm).mpr (start.le.trans (Nat.cast_le.mpr hw)))
    obtain ⟨D,cap,need⟩ := large n (by omega)
    have fits : n+D ≤ w := by
      have h : (n:ℝ)*m ≤ w := (le_div_iff₀ pm).mp (Nat.floor_le (by positivity))
      unfold m at h
      exact_mod_cast (show (n:ℝ)+D ≤ w by linarith)
    have extra : m ≤ (n:ℝ)*γ :=
      (div_le_iff₀ pg).mp (rounding.le.trans (Nat.cast_le.mpr (by omega)))
    have far : (w:ℝ) ≤ (m+γ)*n := by
      have h : (w:ℝ) < ((n:ℝ)+1)*m :=
        (div_lt_iff₀ pm).mp (Nat.lt_floor_add_one _)
      linarith
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left far positive.le)
    rw [← mul_assoc,scale]
    exact need.trans_le (Nat.cast_le.mpr (mono fits))
  · obtain ⟨U,large⟩ := bound 1 (by norm_num)
    obtain ⟨D,_,need⟩ := large U le_rfl
    refine ⟨U+D,fun w hw => ?_⟩
    have low := mul_nonpos_of_nonpos_of_nonneg nonpos (Nat.cast_nonneg (α:=ℝ) w)
    exact (low.trans (mul_nonneg hc.le (Nat.cast_nonneg U))).trans_lt
      (need.trans_le (Nat.cast_le.mpr (mono hw)))

end SmallMachineRank.Entropy
