import SmallMachineRankLookahead
import SmallMachineRankSublinear
import SmallMachineRankSurvivorFibers

/-!
# Distinct values ranked as progress before any numerical descent

Allow an arbitrary relation Q. On a seed surviving n+t ticks, any
accepted value in the first n steps stays at least as large as the
seed through another t ticks. Bounding how many seeds can merge at
one such target gives a lower bound on the number of distinct targets.
-/
namespace SmallMachineRank.Entropy
open SmallMachineRegular SmallMachineFiveArithmetic SmallMachineU.EnvelopeLower Low Real

/-- An n-bit seed survives n+t ticks and the comparison declares
progress at y on that seed's first n ticks. Each y is counted once. -/
noncomputable def targets (Q : Rel) (cut n t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2^(2*n))).filter (fun y =>
    ∃ x ∈ survivors cut n (n+t), Q x y ∧
      ∃ i, 0 < i ∧ i ≤ n ∧ Nat.repeat (rule false) i x = y)

/-- The target size is controlled, and the numerical test at the
target is against the original seed, not the current value. -/
theorem target_witness {Q : Rel} {cut n t y : ℕ} (h : y ∈ targets Q cut n t) :
    n ≤ width y ∧ width y ≤ 2*n ∧ ∃ x, width x = n ∧ cut < x ∧ Q x y ∧
      (∃ i, 0 < i ∧ i ≤ n ∧ Nat.repeat (rule false) i x = y) ∧
      ∀ j ≤ t, x ≤ Nat.repeat (rule false) j y := by
  classical
  obtain ⟨_,x,hx,drop,i,hi,hn,rfl⟩ := Finset.mem_filter.mp h
  obtain ⟨size,pos,safe⟩ := mem_survivors.mp hx
  have lo := width_mono (safe i (by omega))
  have up := width_ceiling collatz_unit x i
  refine ⟨by omega,by omega,x,size,pos,drop,⟨i,hi,hn,rfl⟩,?_⟩
  intro j hj
  rw [← repeat_add]
  exact safe _ (by omega)

/-- Restrict the source set and retain any set of credited values
that covers the accepted visits from those sources. -/
theorem target_cover {Q : Rel} {cut n t : ℕ} (X Y : Finset ℕ)
    (safe : X ⊆ survivors cut n (n+t))
    (keep : ∀ x ∈ X, ∀ i ≤ n, Nat.repeat (rule false) i x ∈ targets Q cut n t →
      Nat.repeat (rule false) i x ∈ Y) :
    X.card ≤ (failures Q cut n).card + (n+1)^2*Y.card := by
  classical
  let F := failures Q cut n
  have sub : X \ F ⊆ survivors cut n (n+t) := Finset.sdiff_subset.trans safe
  have bound := survivor_hits_bound (X \ F) Y n sub
  have cover : X ⊆ F ∪ (X \ F) := by
    intro x hx
    by_cases mem : x ∈ F
    · exact Finset.mem_union_left _ mem
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,mem⟩)
  refine (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (bound ?_) _))
  intro x h
  obtain ⟨hx,miss⟩ := Finset.mem_sdiff.mp h
  have surv := safe hx
  obtain ⟨size,pos,rise⟩ := mem_survivors.mp surv
  have exists_drop : ∃ i, 0 < i ∧ i ≤ n ∧ Q x (Nat.repeat (rule false) i x) := by
    by_contra! no
    exact miss (mem_failures.mpr ⟨size,fun i hi => pos.trans_le (rise i (by omega)),no⟩)
  obtain ⟨i,hi,hn,drop⟩ := exists_drop
  have len := width_ceiling collatz_unit x i
  have small := value_bound (bits (Nat.repeat (rule false) i x))
  rw [value_bits,bits_length] at small
  exact ⟨i,hn,keep x hx i hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (small.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))),x,surv,drop,i,hi,hn,rfl⟩)⟩

/-- A finite inequality for every comparison, without regularity,
transitivity, well-foundedness or any external stopping estimate. -/
theorem target_count (Q : Rel) (cut n t : ℕ) :
    (survivors cut n (n+t)).card ≤ (failures Q cut n).card +
      (n+1)^2*(targets Q cut n t).card :=
  target_cover _ _ (Finset.Subset.refl _) (fun _ _ _ _ h => h)

/-- An input-dependent certificate that demonstrates a numerical drop
from x by continuing from y must spend more than t ticks on each target. -/
theorem target_cost {Q : Rel} {cut n t : ℕ} (d : ℕ → ℕ)
    (cert : ∀ x y, cut < x → Q x y → ∃ j ≤ d y, Nat.repeat (rule false) j y < x)
    {y : ℕ} (h : y ∈ targets Q cut n t) : t < d y := by
  obtain ⟨_,_,x,_,pos,drop,_,safe⟩ := target_witness h
  obtain ⟨j,budget,lt⟩ := cert x y pos drop
  by_contra! le
  exact lt.not_ge (safe j (budget.trans le))

/-- A source count more than twice the failure count absorbs the
failure term at a cost of only three logarithmic factors. -/
theorem target_log {N F Y n : ℕ} (hn : 1 ≤ n) (count : N ≤ F + (n+1)^2*Y)
    (larger : log 2 + log (1+(F:ℝ)) <
      log (1+(N:ℝ))) :
    0 < (Y:ℝ) ∧
    log (1+(N:ℝ)) ≤
      log (Y:ℝ) + 3*log ((n:ℝ)+2) := by
  rw [← log_mul (by norm_num) (by positivity),log_lt_log_iff (by positivity)
    (by positivity)] at larger
  have cnt : (N:ℝ) ≤ (F:ℝ) +
      (n+1:ℝ)^2*(Y:ℝ) := by
    exact_mod_cast count
  have cmp : 1+(N:ℝ) ≤
      2*((n:ℝ)+1)^2*(Y:ℝ) := by linarith
  have pos : 0 < (Y:ℝ) := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos
      (by positivity : (0:ℝ) ≤ 2*((n:ℝ)+1)^2) h
    linarith [Nat.cast_nonneg (α:=ℝ) N]
  refine ⟨pos,?_⟩
  have logs := log_le_log (by positivity) cmp
  rw [log_mul (by positivity) pos.ne',log_mul (by norm_num) (by positivity),log_pow] at logs
  norm_num at logs
  have bound (a : ℝ) (p : 0 < a) (le : a ≤ n+2) := log_le_log p le
  have npos : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith [bound 2 (by norm_num) (by linarith),bound (n+1) (by positivity) (by linarith)]

/-- Any fixed saving on the failure exponent forces exponentially many
distinct targets that stay above the original seed for a linear time.
The conclusion holds at every sufficiently large input width. -/
theorem many_targets {Q : Rel} {cut : ℕ} {ε : ℝ} (pos : 0 < ε)
    (upper : ∃ U : ℕ, ∀ n ≥ U, score Q cut n ≤ (n:ℝ)*(exponent-ε))
    {η : ℝ} (hp : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ U : ℕ, ∀ n ≥ U, ∀ t : ℕ, (t:ℝ) ≤ (n:ℝ)*c →
      0 < (targets Q cut n t).card ∧
      (n:ℝ)*(exponent - η) ≤
        log ((targets Q cut n t).card:ℝ) / log 2 := by
  have l₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have l₃ := log_pos (by norm_num : (1:ℝ) < 3)
  let δ := min ε η * log 2 / 3
  have pd : 0 < δ := by unfold δ; positivity
  obtain ⟨A,bound⟩ := upper
  obtain ⟨B,overhead⟩ := log_allowance 10 δ pd
  refine ⟨min (1/16) (δ/log 3),by positivity,A+B+width cut+34,?_⟩
  intro n hn t ht
  have budget : (t:ℝ)*log 3 ≤ (n:ℝ)*δ := by
    rw [← le_div_iff₀ l₃,mul_div_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))
  have short : 16*t ≤ n := by
    have cap := ht.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _))
    exact_mod_cast (by linarith : 16*(t:ℝ) ≤ n)
  have lower := survivor_log (cut:=cut) (n:=n) (t:=t) (by omega) (by omega)
  have fail := bound n (by omega)
  rw [score,exponent,div_le_iff₀ l₂,mul_assoc,sub_mul,div_mul_cancel₀ _ l₂.ne'] at fail
  have cost := overhead n (by omega)
  norm_num at cost
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have room (z : ℝ) (le : min ε η ≤ z) : 3*((n:ℝ)*δ) ≤ (n:ℝ)*(z*log 2) := by
    unfold δ
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le l₂.le) np.le]
  have extra := log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ (n:ℝ)+2 by simp)
  obtain ⟨many,logs⟩ := target_log (by omega) (target_count Q cut n t)
    (by linarith [room ε (min_le_left _ _),mul_pos np pd])
  refine ⟨by exact_mod_cast many,?_⟩
  rw [le_div_iff₀ l₂,exponent,mul_assoc,sub_mul,div_mul_cancel₀ _ l₂.ne']
  linarith [room η (min_le_right _ _),mul_pos np pd]

/-- A budget d may depend on the whole value instead of just its width.
If a declared drop must be backed by an actual numerical drop within
that budget, exponentially many distinct values require long budgets.
The bound is expressed using the width of each such value. -/
theorem many_costly {Q : Rel} {cut : ℕ} {ε : ℝ} (pos : 0 < ε)
    (upper : ∃ U : ℕ, ∀ n ≥ U, score Q cut n ≤ (n:ℝ)*(exponent-ε))
    (d : ℕ → ℕ)
    (cert : ∀ x y, cut < x → Q x y → ∃ j ≤ d y, Nat.repeat (rule false) j y < x)
    {s : ℝ} (low : s < exponent) :
    ∃ c : ℝ, 0 < c ∧ ∃ U : ℕ, ∀ n ≥ U, ∃ Y : Finset ℕ,
      0 < Y.card ∧ (n:ℝ)*s ≤ log (Y.card:ℝ) / log 2 ∧
      ∀ y ∈ Y, n ≤ width y ∧ width y ≤ 2*n ∧ (width y:ℝ)*c < d y := by
  obtain ⟨c,hc,U,large⟩ := many_targets pos upper (sub_pos.mpr low)
  refine ⟨c/2,by positivity,U,?_⟩
  intro n hn
  let t := ⌊(n:ℝ)*c⌋₊
  obtain ⟨many,bound⟩ := large n hn t (Nat.floor_le (by positivity))
  rw [sub_sub_cancel] at bound
  refine ⟨targets Q cut n t,many,bound,?_⟩
  intro y hy
  obtain ⟨left,right,_⟩ := target_witness hy
  have dl : (n:ℝ)*c < d y := by
    by_contra! le
    exact (target_cost d cert hy).not_ge (Nat.le_floor le)
  have size : (width y:ℝ) ≤ 2*n := by exact_mod_cast right
  exact ⟨left,right,by linarith [mul_le_mul_of_nonneg_right size hc.le]⟩

namespace Lookahead

/-- Minimum through d(x) iterates, with the earliest time breaking ties. -/
def adaptive (d : ℕ → ℕ) (x y : ℕ) : Prop :=
  Prod.Lex (· < ·) (· < ·) (window (fun _ => d y) y) (window (fun _ => d x) x)

theorem adaptive_cert (d : ℕ → ℕ) (x y : ℕ) (h : adaptive d x y) :
    ∃ j ≤ d y, Nat.repeat (rule false) j y < x := by
  obtain ⟨len,hit,_⟩ := window_spec (fun _ => d y) y
  have first := (window_spec (fun _ => d x) x).2.2 0 (Nat.zero_le _)
  simp only [Nat.repeat] at first
  rw [adaptive,Prod.lex_def] at h
  exact ⟨_,len,hit ▸ (show (window (fun _ => d y) y).1 < x by omega)⟩

/-- Allow the choice of scan length to use all input bits. A fixed
saving still forces a linear number of ticks on exponentially many
inputs. No computability assumption on d is used. -/
theorem adaptive_cost {d : ℕ → ℕ} {cut : ℕ} {ε : ℝ} (pos : 0 < ε)
    (upper : ∃ U : ℕ, ∀ n ≥ U, score (adaptive d) cut n ≤ (n:ℝ)*(exponent-ε))
    {s : ℝ} (low : s < exponent) :
    ∃ c : ℝ, 0 < c ∧ ∃ U : ℕ, ∀ n ≥ U, ∃ Y : Finset ℕ,
      0 < Y.card ∧ (n:ℝ)*s ≤ log (Y.card:ℝ) / log 2 ∧
      ∀ y ∈ Y, n ≤ width y ∧ width y ≤ 2*n ∧ (width y:ℝ)*c < d y :=
  many_costly pos upper d (fun x y _ => adaptive_cert d x y) low

end Lookahead
end SmallMachineRank.Entropy
