import SmallMachineRankOptimal

/-!
# Numerical first descent with sublinear extra time

Prescribe a ballot word on the n-1 low bits. Choose its weight for the
entire time horizon, so even an all-even continuation is safe. Moving
the weight up one place then costs a factor of at most three while
it stays below three quarters of the available positions.
-/
namespace SmallMachineRank.Entropy
open SmallMachineRegular SmallMachineFiveArithmetic SmallMachineU.EnvelopeLower Low

/-- Exact-width seeds above a fixed cutoff that do not fall below
their start during the first K shortcut steps. -/
noncomputable def survivors (cut n K : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2^n)).filter (fun x =>
    width x = n ∧ cut < x ∧ ∀ j ≤ K, x ≤ Nat.repeat (rule false) j x)

@[simp] theorem mem_survivors {cut n K x : ℕ} :
    x ∈ survivors cut n K ↔
      width x = n ∧ cut < x ∧ ∀ j ≤ K, x ≤ Nat.repeat (rule false) j x := by
  classical
  rw [survivors,Finset.mem_filter,Finset.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have lt := value_bound (bits x)
  rwa [value_bits,bits_length,h.1] at lt

/-- A nonnegative time budget g(n) = o(n), with no monotonicity requirement. -/
def Sublinear (g : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U : ℕ, ∀ n ≥ U, (g n : ℝ) ≤ (n:ℝ)*ε

/-- Sufficient odd weight in a prefix-safe word already pays for every
possible continuation through time K. -/
private theorem paid_ticks {x m K : ℕ} {w : List Bool}
    (par : parity x m = w) (cnt : w.count true = threshold K)
    (rise : ∀ j ≤ m, 2^j ≤ 3^((w.take j).count true)) (j : ℕ) (hj : j ≤ K) :
    x ≤ Nat.repeat (rule false) j x := by
  have growth : 2^j ≤ 3^tailOdds x j := by
    by_cases early : j ≤ m
    · rw [← parity_count,← parity_take x early,par]
      exact rise _ early
    have count : threshold K ≤ tailOdds x j := by
      rw [← cnt,← par,parity_count]
      exact tailOdds_mono x (by omega)
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans
      ((threshold_pow K).trans (Nat.pow_le_pow_right (by decide) count))
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
  rw [tail_affine]
  exact (Nat.mul_le_mul_right x growth).trans (Nat.le_add_right _ _)

/-- An exact bound at every horizon whose critical weight fits in the
m free input positions. The last input bit fixes the width. -/
theorem survivor_ballot {cut m K : ℕ} (hm : 0 < m) (hc : width cut ≤ m)
    (long : m ≤ K) (room : threshold K ≤ m) :
    m.choose (threshold K) ≤ m * (survivors cut (m+1) K).card := by
  have grow := (Nat.pow_le_pow_right (by decide : 0 < 2) long).trans (threshold_pow K)
  obtain ⟨S,many,good⟩ := ballot m (threshold K) hm room grow
  refine many.trans (Nat.mul_le_mul_left m ?_)
  apply Finset.card_le_card_of_surjOn (fun x => parity x m)
  intro w hw
  obtain ⟨len,cnt,rise⟩ := good w hw
  obtain ⟨k,small,eq⟩ := realize_word w
  rw [len] at small eq
  let x := k + 2^m * 1
  have size : width x = m+1 := by
    unfold x
    rw [Nat.add_comm,Nat.mul_comm _ 1,width_plus (by decide) small,
      (width_one (by decide : 0 < 1)).mpr rfl,Nat.add_comm]
  have pos : cut < x := by
    by_contra! h
    have := width_mono h
    omega
  have par : parity x m = w := (append_high _ _ _).trans eq
  exact ⟨x,mem_survivors.mpr ⟨size,pos,paid_ticks par cnt rise⟩,par⟩

private theorem weight_cost {m a k : ℕ} (le : a ≤ k) (room : 4*k ≤ 3*m) :
    m.choose a ≤ 3^(k-a) * m.choose k := by
  induction k, le using Nat.le_induction with
  | base => simp
  | succ k le ih =>
    have step : m.choose k ≤ 3 * m.choose (k+1) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
      rw [Nat.mul_assoc,Nat.choose_succ_right_eq,Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    refine (ih (by omega)).trans ?_
    rw [show k+1-a = k-a+1 by omega,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ step

/-- The cost compared with the original width is at most a factor
three per extra tick, up to a linear factor. -/
theorem survivor_count {cut n t : ℕ} (hc : width cut < n) (room : 8*t+17 ≤ n) :
    n.choose (threshold n) ≤ 3^(t+2) * n * (survivors cut n (n+t)).card := by
  let m := n-1
  have nm : m+1 = n := by unfold m; omega
  have space : 4*threshold (n+t) ≤ 3*m := by
    have := threshold_high (n+t)
    omega
  have le : threshold m ≤ threshold (n+t) :=
    threshold_min ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : m ≤ n+t)).trans (threshold_pow _))
  have hi : threshold (n+t) ≤ threshold m + (t+1) := by
    apply threshold_min
    rw [show n+t = m+(t+1) by omega,Nat.pow_add 2 m,Nat.pow_add 3 (threshold m)]
    exact Nat.mul_le_mul (threshold_pow m) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (t+1))
  have many := survivor_ballot (m:=m) (cut:=cut) (K:=n+t) (by omega)
    (by omega) (by omega) (by omega)
  rw [nm] at many
  calc
    _ ≤ 3^(n-m) * m.choose (threshold m) := choose_bound (by omega)
    _ ≤ 3^(n-m) * (3^(threshold (n+t)-threshold m) * m.choose (threshold (n+t))) :=
      Nat.mul_le_mul_left _ (weight_cost le space)
    _ ≤ _ := by
      rw [← Nat.mul_assoc,← Nat.pow_add,Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (many.trans (Nat.mul_le_mul_right _ (by omega)))

open Real

theorem survivor_log {cut n t : ℕ} (hc : width cut < n) (room : 8*t+17 ≤ n) :
    (n:ℝ)*entropy ≤ log (1+((survivors cut n (n+t)).card:ℝ)) +
      (t:ℝ)*log 3 + 7*log ((n:ℝ)+2) := by
  have cp : 0 < (n.choose (threshold n) : ℝ) := by
    exact_mod_cast Nat.choose_pos (threshold_le n)
  have h : (n.choose (threshold n) : ℝ) ≤
      3^(t+2) * ((n:ℝ)+2) * (1+((survivors cut n (n+t)).card:ℝ)) := by
    calc
      _ ≤ 3^(t+2) * (n:ℝ) * ((survivors cut n (n+t)).card:ℝ) := by
        exact_mod_cast survivor_count hc room
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (by simp) (by positivity))
        (by simp) (by positivity) (by positivity)
  have cmp := log_le_log cp h
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow] at cmp
  push_cast at cmp
  have np : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have l := log_le_log (by norm_num : (0:ℝ) < 3) (by linarith : (3:ℝ) ≤ n+2)
  linarith [(choose_log n).1]

/-- Any sublinear extension of the n-tick numerical test still has at
least the critical exponent at every sufficiently large width. -/
theorem survivor_lower (cut : ℕ) {g : ℕ → ℕ} (hg : Sublinear g)
    (ε : ℝ) (pos : 0 < ε) :
    ∃ U : ℕ, ∀ n ≥ U, (n:ℝ)*(exponent-ε) ≤
      Real.log (1+((survivors cut n (n+g n)).card:ℝ)) / Real.log 2 := by
  have l₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have l₃ := log_pos (by norm_num : (1:ℝ) < 3)
  obtain ⟨U,small⟩ := hg (1/16) (by norm_num)
  obtain ⟨V,little⟩ := hg (ε*log 2/2/log 3) (by positivity)
  obtain ⟨W,cost⟩ := log_allowance 7 (ε*log 2/2) (by positivity)
  refine ⟨U+V+W+width cut+34,?_⟩
  intro n hn
  have cap : 16*g n ≤ n := by
    have := small n (by omega)
    exact_mod_cast (by linarith : 16*(g n:ℝ) ≤ (n:ℝ))
  have budget := little n (by omega)
  rw [← mul_div_assoc,le_div_iff₀ l₃] at budget
  have logs := cost n (by omega)
  norm_num at logs
  have estimate := survivor_log (cut:=cut) (n:=n) (t:=g n) (by omega) (by omega)
  unfold exponent
  rw [le_div_iff₀ l₂,mul_assoc,sub_mul,div_mul_cancel₀ _ l₂.ne']
  linarith

theorem log_count_mono {s t : Finset ℕ} (incl : s ⊆ t) :
    log (1+(s.card:ℝ)) / log 2 ≤ log (1+(t.card:ℝ)) / log 2 := by
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ) < 2)).le
  exact log_le_log (by positivity) (add_le_add_right (Nat.cast_le.mpr
    (Finset.card_le_card incl)) _)

/-- Extra ticks can only decrease the number of numerical survivors. -/
theorem survivor_upper (cut : ℕ) (g : ℕ → ℕ) (ε : ℝ) (pos : 0 < ε) :
    ∃ U : ℕ, ∀ n ≥ U, log (1+((survivors cut n (n+g n)).card:ℝ)) / log 2 ≤
      (n:ℝ)*(exponent+ε) := by
  obtain ⟨U,bound⟩ := upper_exponent cut ε pos
  refine ⟨U,fun n hn => le_trans (log_count_mono ?_) (bound n hn)⟩
  intro x hx
  obtain ⟨size,hc,safe⟩ := mem_survivors.mp hx
  exact mem_failures.mpr ⟨size,fun j hj => hc.trans_le (safe j (by omega)),
    fun j _ hj => Nat.not_lt_of_le (safe j (by omega))⟩

end SmallMachineRank.Entropy
