import SmallMachineRankCollisionPairs

/-!
# The exponential rate of disjoint pairs that merge before first descent

Even after requiring one specific collision at tick 34, the surviving
pairs grow at the same exponential rate as all numerical survivors.
This does not compare the counts up to a constant factor.
-/
namespace SmallMachineRank.Entropy
open Real

/-- Reserving 35 positions loses a constant in the logarithm of the
count. Choosing a safe rotation and rounding the weight cost O(log n). -/
theorem pair_log (m : ℕ) (hm : 2 ≤ m) :
    (m:ℝ) * (exponent * log 2) ≤
      log ((pairStarts (35+m)).card:ℝ) + 8*log ((m:ℝ)+2) := by
  have room : threshold (m+1) ≤ m := by have := threshold_high (m+1); omega
  have weight : horizon 0 m = m+1 := by simp [horizon]
  have h := horizon_log (c:=0) le_rfl (by simpa using freq_lt)
    (m:=m) (A:=(pairStarts (35+m)).card) (weight ▸ room) (by rw [weight]; exact pair_count m hm)
  rwa [rate_zero] at h

/-- The ordinary logarithm of the actual pair count, converted to bits,
has limiting slope h. There is no hypothesis on injectivity or on
termination of Collatz. -/
theorem pair_rate (ε : ℝ) (pos : 0 < ε) :
    ∃ U : ℕ, ∀ n ≥ U, 0 < (pairStarts n).card ∧
      (n:ℝ)*(exponent-ε) ≤ log ((pairStarts n).card:ℝ) / log 2 ∧
      log ((pairStarts n).card:ℝ) / log 2 ≤ (n:ℝ)*(exponent+ε) := by
  have l₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have pe := half_pos (mul_pos pos l₂)
  obtain ⟨U,small⟩ := log_allowance 8 (ε*log 2/2) pe
  obtain ⟨V,large⟩ := exists_nat_gt ((35*(exponent*log 2))/(ε*log 2/2))
  obtain ⟨W,upper⟩ := survivor_upper 1 (fun _ => 0) ε pos
  refine ⟨U+V+W+37,?_⟩
  intro n hn
  have count := pair_exists n (by omega)
  refine ⟨count,?_,?_⟩
  · let m := n-35
    have mn : 35+m = n := by unfold m; omega
    have eq : (35:ℝ)+m = n := by exact_mod_cast mn
    have bound := pair_log m (by omega)
    rw [mn] at bound
    have cost := small m (by omega)
    norm_num at cost
    have fixed := (div_le_iff₀ pe).mp (large.le.trans (Nat.cast_le.mpr (by omega : V ≤ n)))
    rw [le_div_iff₀ l₂]
    rw [← eq] at fixed ⊢
    linarith [mul_pos pos l₂]
  · have cmp : (pairStarts n).card ≤ (survivors 1 n (n+0)).card :=
      Finset.card_le_card (fun _ hx => (mem_pairStarts.mp hx).1)
    refine le_trans (div_le_div_of_nonneg_right (log_le_log ?_ ?_) l₂.le) (upper n (by omega))
    · exact_mod_cast count
    · exact (Nat.cast_le.mpr cmp).trans (by simp)

end SmallMachineRank.Entropy
