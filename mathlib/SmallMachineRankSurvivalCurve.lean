import SmallMachineRankBudgetEntropy

/-!
# A lower curve for the ordinary first-descent count

The low n−1 bits prescribe a parity word, and the remaining bit fixes
the width. Deleting one position from the binomial coefficient costs
at most a factor n. We keep the actual count, without adding one, and
take a lower limit without assuming the existence of a limit.
-/
namespace SmallMachineRank.Entropy
open Real Filter SmallMachineRegular

private theorem drop_bit {n k : ℕ} (room : k < n) :
    n.choose k ≤ n * (n-1).choose k := by
  calc
    _ ≤ n.choose k * (n-k) := Nat.le_mul_of_pos_right _ (by omega)
    _ = _ := by
      have h := Nat.choose_mul_succ_eq (n-1) k
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.mul_comm] at h
      exact h.symm

/-- Finite bound for the precise rounded horizon n + ⌈cn⌉. The word
pays for one further tick so the same weight estimate applies to n bits. -/
theorem survival_curve_log {cut n : ℕ} {c : ℝ} (hc : 0 ≤ c) (hp : (1+c)*freq < 1)
    (hn : 2 ≤ n) (above : width cut < n) (room : threshold (horizon c n) < n) :
    0 < (survivors cut n (n+⌈c*n⌉₊)).card ∧
    (n:ℝ)*(rate c * log 2) ≤
      log ((survivors cut n (n+⌈c*n⌉₊)).card:ℝ) + 9*log ((n:ℝ)+2) := by
  let A := (survivors cut n (n+⌈c*n⌉₊)).card
  have long : n-1 ≤ horizon c n := by unfold horizon; omega
  have many := survivor_ballot (cut:=cut) (m:=n-1) (by omega) (by omega) long
    (by omega : threshold (horizon c n) ≤ n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at many
  have incl : survivors cut n (horizon c n) ⊆ survivors cut n (n+⌈c*n⌉₊) := by
    intro x hx
    obtain ⟨size,large,safe⟩ := mem_survivors.mp hx
    exact mem_survivors.mpr ⟨size,large,fun j hj => safe j (by unfold horizon; omega)⟩
  have count : n.choose (threshold (horizon c n)) ≤ n * (n*A) := by
    apply (drop_bit room).trans
    exact Nat.mul_le_mul_left _ (many.trans
      (Nat.mul_le_mul (Nat.sub_le _ _) (Finset.card_le_card incl)))
  have pos : 0 < A := by
    by_contra! small
    have := Nat.choose_pos room.le
    rw [show A = 0 by omega,Nat.mul_zero,Nat.mul_zero] at count
    omega
  refine ⟨pos,?_⟩
  have npos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have bound := horizon_log hc hp room.le count
  rw [Nat.cast_mul,log_mul npos.ne' (by positivity)] at bound
  change (n:ℝ)*(rate c * log 2) ≤ log (A:ℝ) + 9*log ((n:ℝ)+2)
  linarith [log_le_log npos (show (n:ℝ) ≤ n+2 by linarith)]

/-- At every sufficiently large width, the raw count is positive and
has at least the indicated exponential rate up to any positive error. -/
theorem survival_curve_eventually (cut : ℕ) {c : ℝ} (hc : 0 ≤ c) (hp : (1+c)*freq < 1)
    (ε : ℝ) (pos : 0 < ε) :
    ∃ U : ℕ, ∀ n ≥ U, 0 < (survivors cut n (n+⌈c*n⌉₊)).card ∧
      (n:ℝ)*(rate c-ε) ≤ log ((survivors cut n (n+⌈c*n⌉₊)).card:ℝ) / log 2 := by
  obtain ⟨V,slack⟩ := exists_nat_gt (3/(1-(1+c)*freq))
  have l₂ := log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨W,cost⟩ := log_allowance 9 (ε*log 2) (mul_pos pos l₂)
  refine ⟨V+W+width cut+2,?_⟩
  intro n hn
  have room : threshold (horizon c n) < n := by
    have cmp := (div_lt_iff₀ (sub_pos.mpr hp)).mp
      (slack.trans_le (Nat.cast_le.mpr (by omega : V ≤ n)))
    exact_mod_cast (by linarith [(horizon_weight hc n).2] :
      (threshold (horizon c n):ℝ) < n)
  obtain ⟨p,h⟩ := survival_curve_log (cut:=cut) hc hp (by omega) (by omega) room
  refine ⟨p,?_⟩
  have bound := cost n (by omega)
  norm_num at bound
  rw [le_div_iff₀ l₂]
  linarith

/-- The lower bound holds for the liminf, not just along a subsequence. -/
theorem survival_curve_liminf (cut : ℕ) {c : ℝ} (hc : 0 ≤ c) (hp : (1+c)*freq < 1) :
    rate c ≤ liminf (fun n : ℕ =>
      log ((survivors cut n (n+⌈c*n⌉₊)).card:ℝ) / log 2 / n) atTop := by
  have l₂ := log_pos (by norm_num : (1:ℝ) < 2)
  apply le_of_forall_sub_le
  intro ε pos
  obtain ⟨U,bound⟩ := survival_curve_eventually cut hc hp ε pos
  apply le_liminf_of_le
  · apply isCoboundedUnder_ge_of_eventually_le _ (x:=1)
    refine eventually_atTop.mpr ⟨U+1,?_⟩
    intro n hn
    have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have p := (bound n (by omega)).1
    have size : (survivors cut n (n+⌈c*n⌉₊)).card ≤ 2^n :=
      (Finset.card_filter_le _ _).trans (Finset.card_range _).le
    have upper := log_le_log (by positivity)
      (show ((survivors cut n (n+⌈c*n⌉₊)).card:ℝ) ≤ (2:ℝ)^n by exact_mod_cast size)
    rw [log_pow] at upper
    rw [div_le_iff₀ np,one_mul,div_le_iff₀ l₂]
    exact upper
  · refine eventually_atTop.mpr ⟨U+1,?_⟩
    intro n hn
    have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [le_div_iff₀ np,mul_comm]
    exact (bound n (by omega)).2

end SmallMachineRank.Entropy
