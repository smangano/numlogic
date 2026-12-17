import SmallMachineRankEntropyRate
import SmallMachineRankSublinear

/-!
# A binomial lower bound for a longer clock

For a block of m free bits reserve enough odd ticks to pay for
m + ⌈cm⌉ + 1 steps. The extra one covers the high input bit.
An elementary near-mode estimate suffices, with no Stirling input.
-/
namespace SmallMachineRank.Entropy
open Real SmallMachineRegular

noncomputable def horizon (c : ℝ) (m : ℕ) := m + ⌈c*m⌉₊ + 1

theorem horizon_bounds {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    (1+c)*m+1 ≤ (horizon c m:ℝ) ∧ (horizon c m:ℝ) ≤ (1+c)*m+2 := by
  unfold horizon
  push_cast
  constructor
  · linarith [Nat.le_ceil (c*m)]
  · linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ c*m)]

/-- The threshold lies at most three places above the target mean. -/
theorem horizon_weight {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    (m:ℝ)*((1+c)*freq) + freq ≤ (threshold (horizon c m):ℝ) ∧
    (threshold (horizon c m):ℝ) ≤ (m:ℝ)*((1+c)*freq) + 3 := by
  obtain ⟨lo,hi⟩ := horizon_bounds hc m
  obtain ⟨a,b⟩ := threshold_log (horizon c m)
  constructor
  · linarith [mul_le_mul_of_nonneg_right lo freq_pos.le]
  · linarith [mul_le_mul_of_nonneg_right hi freq_pos.le,freq_lt]

theorem horizon_room {c : ℝ} (hc : 0 ≤ c) (hp : (1+c)*freq < 1) :
    ∃ U : ℕ, ∀ m ≥ U, threshold (horizon c m) ≤ m := by
  obtain ⟨U,h⟩ := exists_nat_gt (3/(1-(1+c)*freq))
  refine ⟨U,fun m hm => ?_⟩
  have cmp := (div_le_iff₀ (sub_pos.mpr hp)).mp (h.le.trans (Nat.cast_le.mpr hm))
  exact_mod_cast (by linarith [(horizon_weight hc m).2] :
    (threshold (horizon c m):ℝ) ≤ m)

private theorem shift_weight {m q k : ℕ} (le : q ≤ k) (room : k ≤ m) :
    m.choose q ≤ (m+1)^(k-q) * m.choose k := by
  induction k, le using Nat.le_induction with
  | base => simp
  | succ j le ih =>
    have step : m.choose j ≤ (m+1) * m.choose (j+1) := by
      calc
        _ ≤ m.choose j * (m-j) := Nat.le_mul_of_pos_right _ (by omega)
        _ = m.choose (j+1) * (j+1) := (Nat.choose_succ_right_eq _ _).symm
        _ ≤ _ := by rw [Nat.mul_comm (m+1)]; exact Nat.mul_le_mul_left _ (by omega)
    rw [show j+1-q = j-q+1 by omega,Nat.pow_succ,Nat.mul_assoc]
    exact (ih (by omega)).trans (Nat.mul_le_mul_left _ step)

/-- Finite bound for either a ballot alphabet or a set of surviving
seeds. The polynomial overhead is uniform up to the last feasible m. -/
theorem horizon_log {c : ℝ} (hc : 0 ≤ c) (hp : (1+c)*freq < 1) {m A : ℕ}
    (room : threshold (horizon c m) ≤ m)
    (many : m.choose (threshold (horizon c m)) ≤ m*A) :
    (m:ℝ)*(rate c * log 2) ≤ log (A:ℝ) + 8*log ((m:ℝ)+2) := by
  let p := (1+c)*freq
  let k := threshold (horizon c m)
  let q := ⌈(m:ℝ)*p⌉₊
  have half : 1-p ≤ p := by
    unfold p
    linarith [freq_gt,mul_nonneg hc freq_pos.le]
  have pp : 0 < p := by unfold p; exact mul_pos (by linarith) freq_pos
  have qp : 0 < 1-p := sub_pos.mpr hp
  have base : (m:ℝ)*p ≤ (q:ℝ) := Nat.le_ceil _
  have top : (q:ℝ) ≤ (m:ℝ)*p+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)*p)).le
  obtain ⟨lo,hi⟩ := horizon_weight hc m
  change (m:ℝ)*p+freq ≤ (k:ℝ) at lo
  change (k:ℝ) ≤ (m:ℝ)*p+3 at hi
  change k ≤ m at room
  have qk : q ≤ k := Nat.ceil_le.mpr (by linarith [freq_pos])
  have qm := qk.trans room
  have shift : k ≤ q+3 := by exact_mod_cast (by linarith : (k:ℝ) ≤ (q:ℝ)+3)
  have pos : 0 < A := Nat.pos_of_ne_zero fun z => by
    rw [z,Nat.mul_zero] at many
    exact (Nat.choose_pos room).not_ge many
  have comp : m.choose q ≤ (m+1)^4 * A := by
    refine (shift_weight qk room).trans ?_
    rw [show 4 = 3+1 by rfl,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
      (many.trans (Nat.mul_le_mul_right _ (by omega)))
  have prob := (near_mode pp hp half qm base top).2
  have mass : 1 ≤ ((m:ℝ)+1)^2 * ((p^q*(1-p)^(m-q)) * (((m:ℝ)+1)^4*A)) :=
    prob.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by exact_mod_cast comp) (by positivity)) (by positivity))
  have weight := log_nonneg mass
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow,Nat.cast_sub qm] at weight
  norm_num at weight
  have slack : p/(1-p) ≤ ((m:ℝ)+2)^2 := by
    have mk : (k:ℝ) ≤ m := by exact_mod_cast room
    have thick : 1 ≤ 2*(m:ℝ)*(1-p) := by linarith [freq_gt]
    rw [div_le_iff₀ qp]
    have : p < 1 := hp
    exact le_trans (this.le.trans thick)
      (mul_le_mul_of_nonneg_right (by nlinarith) qp.le)
  have odds := log_le_log (div_pos pp qp) slack
  rw [log_div pp.ne' qp.ne',log_pow] at odds
  norm_num at odds
  have err := mul_le_of_le_one_left (sub_nonneg.mpr (log_le_log qp half))
    (show (q:ℝ)-m*p ≤ 1 by linarith)
  rw [rate,div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne']
  change (m:ℝ)*(-(p*log p+(1-p)*log (1-p))) ≤ _
  linarith [log_le_log (by positivity : 0 < (m:ℝ)+1) (by linarith : (m:ℝ)+1 ≤ (m:ℝ)+2)]

end SmallMachineRank.Entropy
