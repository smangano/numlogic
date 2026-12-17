import SmallMachineRankBudgetEntropy
import SmallMachineRankPacked

/-!
# Many long survivors with bounded intermediate widths

Use a fixed, sufficiently long block at the desired odd frequency.
Repeating it independently loses arbitrarily little entropy per input
bit. The incomplete final block has bounded cost at all larger widths.
-/
namespace SmallMachineRank.Entropy
open Real SmallMachineRegular

/-- Once the block is long enough, the available words in each block
have exponential rate strictly larger than any r below the curve. -/
private theorem alphabet {c r : ℝ} (hc : 0 ≤ c) (hp : (1+c)*freq < 1)
    (hr : r < rate c) :
    ∃ U : ℕ, ∀ m ≥ U, ∀ A : ℕ, m.choose (threshold (horizon c m)) ≤ m*A →
      (m:ℝ)*(r*log 2) < log (A:ℝ) := by
  have l₂ := log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨U,room⟩ := horizon_room hc hp
  obtain ⟨V,small⟩ := log_allowance 8 ((rate c-r)*log 2/2)
    (half_pos (mul_pos (sub_pos.mpr hr) l₂))
  refine ⟨U+V+1,?_⟩
  intro m hm A many
  have h := horizon_log hc hp (room m (by omega)) many
  have cost := small m (by omega)
  norm_num at cost
  have pm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  linarith [mul_pos pm (mul_pos (sub_pos.mpr hr) l₂)]

/-- The one extra guaranteed tick per block pays for the last high bit
and the part of the budget attributable to the remainder d. -/
private theorem packed_time {m l d n : ℕ} {c : ℝ}
    (hp : (1+c)*freq < 1) (hn : n = l*m+d+1) (hd : d < m) (hl : 2*m+2 ≤ l) :
    n + ⌈c*n⌉₊ ≤ l*horizon c m + d := by
  have small : c < 1 := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h freq_pos.le,freq_gt]
  have cm : (c*(d+1:ℝ)) ≤ m := by
    have : (d:ℝ)+1 ≤ m := by exact_mod_cast hd
    exact (mul_le_of_le_one_left (by positivity) small.le).trans this
  have time : c*(n:ℝ) ≤ ((l*⌈c*m⌉₊+(l-1):ℕ):ℝ) := by
    have pl : 1 ≤ l := by omega
    have extra : (m:ℝ)+1 ≤ l := by exact_mod_cast (by omega : m+1 ≤ l)
    rw [hn]
    push_cast [Nat.cast_sub pl]
    linarith [mul_le_mul_of_nonneg_left (Nat.le_ceil (c*m)) (Nat.cast_nonneg (α:=ℝ) l)]
  have fits := Nat.ceil_le.mpr time
  unfold horizon
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
  omega

/-- The width overhead of the complete blocks is at most four extra
bits per block, and all remaining costs fit in two more bits per block. -/
private theorem packed_size {m l d n : ℕ} {c γ : ℝ} (hc : 0 ≤ c) (pg : 0 < γ)
    (hn : n = l*m+d+1) (hl : 2*m+2 ≤ l) (large : 6 ≤ γ*m) :
    ((l*(horizon c m-m+2)+2*m+2:ℕ):ℝ) ≤ (c+γ)*n := by
  have u : m ≤ horizon c m := by unfold horizon; omega
  have len : (l:ℝ)*m ≤ n := by exact_mod_cast (show l*m ≤ n by omega)
  have extra : 2*(m:ℝ)+2 ≤ l := by exact_mod_cast hl
  push_cast [Nat.cast_sub u]
  linarith [mul_le_mul_of_nonneg_left (horizon_bounds hc m).2 (Nat.cast_nonneg (α:=ℝ) l),
    mul_le_mul_of_nonneg_left large (Nat.cast_nonneg (α:=ℝ) l),
    mul_le_mul_of_nonneg_left len (add_nonneg hc pg.le),Nat.cast_nonneg (α:=ℝ) l]

/-- For any fixed positive width allowance γ and any rate below the
entropy curve, every sufficiently large width supplies at least that
rate of seeds surviving n + ⌈cn⌉ ticks. All widths during the first n
ticks are bounded simultaneously. -/
theorem confined_rate {c r : ℝ} (hc : 0 ≤ c) (hp : (1+c)*freq < 1)
    (hr : r < rate c) (cut : ℕ) {γ : ℝ} (pg : 0 < γ) :
    ∃ U : ℕ, ∀ n ≥ U, ∃ D : ℕ, (D:ℝ) ≤ (c+γ)*n ∧
      (n:ℝ)*r < log (1+((confined cut n (n+⌈c*n⌉₊) D).card:ℝ)) / log 2 := by
  obtain ⟨U,gain⟩ := alphabet hc hp hr
  obtain ⟨V,fit⟩ := horizon_room hc hp
  obtain ⟨W,cap⟩ := exists_nat_gt (6/γ)
  let m := U+V+W+1
  have hm : 0 < m := by unfold m; omega
  have large : 6 ≤ γ*m := by
    rw [mul_comm,← div_le_iff₀ pg]
    exact cap.le.trans (Nat.cast_le.mpr (by unfold m; omega))
  have room := fit m (by unfold m; omega)
  obtain ⟨A,many,pack⟩ := packed hm (by unfold horizon; omega) room
  have positive := sub_pos.mpr (gain m (by unfold m; omega) A many)
  have pa : 0 < A := Nat.pos_of_ne_zero fun h => by
    rw [h,Nat.mul_zero] at many
    exact (Nat.choose_pos room).not_ge many
  obtain ⟨L,enough⟩ := exists_nat_gt ((m:ℝ)*|r*log 2|/(log (A:ℝ)-m*(r*log 2)))
  refine ⟨(2*m+2+L)*m+width cut+1,?_⟩
  intro n hn
  let l := (n-1)/m
  let d := (n-1)%m
  have big : 2*m+2+L ≤ l := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have hd : d < m := Nat.mod_lt _ hm
  have len : n = l*m+d+1 := by
    have eq : d+l*m = n-1 := by rw [Nat.mul_comm l]; exact Nat.mod_add_div _ _
    omega
  let D := l*(horizon c m-m+2)+2*m+2
  refine ⟨D,packed_size hc pg len (by omega) large,?_⟩
  have cnt : A^l ≤ (confined cut n (n+⌈c*n⌉₊) D).card := by
    have h := pack cut l d hd (by omega) (n+⌈c*n⌉₊) (by omega)
      (packed_time hp len hd (by omega))
    rw [← len] at h
    exact h
  have lower := log_le_log (by positivity : (0:ℝ) < (A:ℝ)^l)
    (show (A:ℝ)^l ≤ 1+((confined cut n (n+⌈c*n⌉₊) D).card:ℝ) by
      rw [← Nat.cast_pow]
      exact (Nat.cast_le.mpr cnt).trans (by simp))
  rw [log_pow] at lower
  have saved := (div_lt_iff₀ positive).mp (enough.trans_le (Nat.cast_le.mpr (by omega : L ≤ l)))
  have tail : ((d:ℝ)+1)*(r*log 2) ≤ (m:ℝ)*|r*log 2| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (abs_nonneg _))
  have size : (n:ℝ) = l*(m:ℝ)+d+1 := by exact_mod_cast len
  rw [lt_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  apply lt_of_lt_of_le _ lower
  rw [size]
  linarith

end SmallMachineRank.Entropy
