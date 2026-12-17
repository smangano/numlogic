import SmallMachineRankWaiting
import SmallMachineRankSublinear
import SmallMachineRankLookaheadWindow
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# From a stopping-time count to an upper exponent

The external input is a proposition, not a new axiom. We spell out the
definitions in the displayed signatures of Nashida's revision r7, including
the statement retained from revision r6. No external proof is imported.
-/
namespace SmallMachineRank.Entropy.Stopping
open SmallMachineRegular SmallMachineFiveArithmetic Real

/-- Ordinary numerical stopping time greater than K, including equality
with the starting value at an intermediate time. -/
def SigmaGt (x K : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ K → x ≤ CollatzDescent.step^[j] x

noncomputable def SigmaCount (K X : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 X).filter (fun x => SigmaGt x K)).card

noncomputable def Hb (p : ℝ) : ℝ :=
  -(p * logb 2 p) - (1-p) * logb 2 (1-p)

noncomputable def cc : ℝ := 1 - Hb (1 / logb 2 3)

/-- The conclusion of the external ordinary stopping-time estimate at
one pair of parameters. SigmaCount has both endpoints included. -/
def Bound (α ε : ℝ) : Prop :=
  ∃ K₀ : ℕ, ∀ K ≥ K₀, (SigmaCount K ⌊(2:ℝ)^(α * K)⌋₊ : ℝ) ≤
    (2:ℝ)^((α * (1 - cc) - ε) * K)

theorem entropy_eq : 1 - cc = exponent := by
  unfold cc Hb exponent entropy freq logb
  rw [one_div_div]
  ring

theorem step_eq (x j : ℕ) :
    CollatzDescent.step^[j] x = Nat.repeat (rule false) j x := by
  rw [arithmetic_step]
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih]; rfl

private theorem one_survives (K : ℕ) : SigmaGt 1 K := by
  have h (j : ℕ) : 1 ≤ CollatzDescent.step^[j] 1 := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',CollatzDescent.step]
      split <;> omega
  exact fun j _ _ => h j

/-- The extra one used in score is paid for by the seed 1. It belongs
to the external count at every horizon and is outside every width n ≥ 2. -/
theorem interval_count {cut n K X : ℕ} (hn : 2 ≤ n) (big : 2^n ≤ X) :
    1 + (survivors cut n K).card ≤ SigmaCount K X := by
  classical
  have out : 1 ∉ survivors cut n K := by
    intro h
    have := (mem_survivors.mp h).1
    rw [(width_one (by decide : 0 < 1)).mpr rfl] at this
    omega
  rw [Nat.add_comm,← Finset.card_insert_of_notMem out]
  unfold SigmaCount
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hs
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨le_rfl,(Nat.one_le_pow n 2 (by decide)).trans big⟩,one_survives K⟩
  have pos := (mem_survivors.mp hs).2.1
  have lt := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,lt.le.trans big⟩,?_⟩
  intro j _ hj
  rw [step_eq]
  exact (mem_survivors.mp hs).2.2 j hj

/-- Rounding the time up costs only a constant on the logarithmic scale.
Using a larger time than the rounded one is also allowed. -/
theorem long_upper {α ε : ℝ} (ha : 0 < α) (ha' : α ≤ 1) (bound : Bound α ε)
    (cut : ℕ) (η : ℝ) (pos : 0 < η) :
    ∃ U : ℕ, ∀ n ≥ U, ∀ t : ℕ, (n:ℝ) ≤ (t:ℝ)*α →
      log (1+((survivors cut n t).card:ℝ)) / log 2 ≤
        (n:ℝ)*(exponent-ε/α+η) := by
  obtain ⟨K₀,estimate⟩ := bound
  let c := α * exponent - ε
  obtain ⟨U,hu⟩ := exists_nat_gt (|c|/η)
  refine ⟨max 2 (max K₀ U),?_⟩
  intro n hn t ht
  let K := ⌈(n:ℝ)/α⌉₊
  have lo : (n:ℝ)/α ≤ (K:ℝ) := Nat.le_ceil _
  have hi : (K:ℝ) ≤ (n:ℝ)/α + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)/α)).le
  have kt : K ≤ t := Nat.ceil_le.mpr ((div_le_iff₀ ha).mpr ht)
  have nk : n ≤ K := by
    have cmp := (div_le_iff₀ ha).mp lo
    exact_mod_cast cmp.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ha')
  have cover : 2^n ≤ ⌊(2:ℝ)^(α*K)⌋₊ := by
    apply Nat.le_floor
    push_cast
    rw [← Real.rpow_natCast,mul_comm α]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_iff₀ ha).mp lo)
  have subset : survivors cut n t ⊆ survivors cut n K := by
    intro x h
    obtain ⟨size,above,safe⟩ := mem_survivors.mp h
    exact mem_survivors.mpr ⟨size,above,fun j hj => safe j (hj.trans kt)⟩
  have cnt := (Nat.add_le_add_left (Finset.card_le_card subset) 1).trans
    (interval_count (by omega) cover)
  have est := estimate K (by omega)
  rw [entropy_eq] at est
  have h : 1+((survivors cut n t).card:ℝ) ≤ (2:ℝ)^(c*K) := by
    refine le_trans ?_ est
    exact_mod_cast cnt
  have offset : c*((K:ℝ)-(n:ℝ)/α) ≤ |c| := by
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (sub_nonneg.mpr lo)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (by linarith))
  have cost : |c| ≤ (n:ℝ)*η := (div_le_iff₀ pos).mp
    (hu.le.trans (Nat.cast_le.mpr (by omega)))
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  refine (Real.log_le_log (by positivity) h).trans ?_
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)]
  apply mul_le_mul_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  have eq : c*((n:ℝ)/α) = (n:ℝ)*(exponent-ε/α) := by
    unfold c
    field_simp
  rw [mul_add,← eq]
  linarith

/-- Compare actual counts, with no added ones or sampling assumption.
Any strictly smaller positive saving than ε/α works. The denominator
can itself include an arbitrary sublinear number of extra tests. -/
theorem fraction {α ε δ : ℝ} (ha : 0 < α) (ha' : α ≤ 1)
    (bound : Bound α ε) (positive : 0 < δ) (small : δ < ε/α)
    {g : ℕ → ℕ} (hg : Sublinear g) (cut : ℕ) :
    ∃ U : ℕ, ∀ n ≥ U, ∀ t : ℕ, (n:ℝ) ≤ (t:ℝ)*α →
      ((survivors cut n t).card:ℝ) ≤
        (2:ℝ)^(-(n:ℝ)*δ) * ((survivors cut n (n+g n)).card:ℝ) := by
  have pos : 0 < (ε/α-δ)/2 := by linarith
  obtain ⟨U,up⟩ := long_upper ha ha' bound cut _ pos
  obtain ⟨V,lo⟩ := survivor_lower cut hg _ pos
  refine ⟨max U V,?_⟩
  intro n hn t ht
  have l₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have top := (div_le_iff₀ l₂).mp (up n (by omega) t ht)
  have bot := (le_div_iff₀ l₂).mp (lo n (by omega))
  have cmp : 1+((survivors cut n t).card:ℝ) ≤
      (2:ℝ)^(-(n:ℝ)*δ) * (1+((survivors cut n (n+g n)).card:ℝ)) := by
    rw [← log_le_log_iff (by positivity) (by positivity),
        log_mul (by positivity) (by positivity),Real.log_rpow (by norm_num : (0:ℝ) < 2)]
    linarith
  have le : (2:ℝ)^(-(n:ℝ)*δ) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) positive.le)
  linarith

/-- The two-width question at the explicit r6 parameters. -/
theorem double_fraction (bound : Bound 0.6 535e-16) (cut : ℕ) :
    ∃ U : ℕ, ∀ n ≥ U, ((survivors cut n (2*n)).card:ℝ) ≤
      (2:ℝ)^(-(n:ℝ)*8.9e-14) * ((survivors cut n n).card:ℝ) := by
  have sub : Sublinear (fun _ => 0) := by
    intro ε pos
    exact ⟨0,fun n _ => by simp; positivity⟩
  obtain ⟨U,h⟩ := fraction (by norm_num) (by norm_num) bound
    (δ:=8.9e-14) (by norm_num) (by norm_num) sub cut
  refine ⟨U,fun n hn => h n hn (2*n) ?_⟩
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) n]

end SmallMachineRank.Entropy.Stopping
