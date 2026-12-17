import SmallMachineRankConfinedRate
import SmallMachineRankTargets

/-!
# A quantitative cost curve for adaptive comparisons

For each extra time fraction c, use survivors whose first n ticks
stay within a controlled bit width. This localizes the exponential
count of expensive targets to a width interval of our choice up to
an arbitrarily small proportional allowance.
-/

namespace SmallMachineRank.Entropy
open Real SmallMachineRegular SmallMachineFiveArithmetic

/-- Every comparison beating the rate at c credits exponentially many
distinct targets before numerical descent. Each target has a witness
that prevents a numerical drop for at least another ⌈c n⌉ ticks. -/
theorem target_curve {Q : Rel} {cut : ℕ} {c r s γ : ℝ}
    (hc : 0 < c) (hp : (1+c)*freq < 1) (hr : r < rate c)
    (upper : ∃ U : ℕ, ∀ n ≥ U, score Q cut n ≤ (n:ℝ)*r)
    (hs : s < rate c) (pg : 0 < γ) :
    ∃ U : ℕ, ∀ n ≥ U, ∃ Y : Finset ℕ, 0 < Y.card ∧
      (n:ℝ)*s ≤ log (Y.card:ℝ) / log 2 ∧
      ∀ y ∈ Y, n ≤ width y ∧ (width y:ℝ) ≤ (1+c+γ)*n ∧ y ∈ targets Q cut n ⌈c*n⌉₊ := by
  have l₂ := log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨p,gap,below⟩ := exists_between (max_lt hr hs)
  obtain ⟨A,cap⟩ := upper
  obtain ⟨B,many⟩ := confined_rate hc.le hp below cut pg
  obtain ⟨C,slack⟩ := log_allowance 3 ((p-max r s)*log 2) (mul_pos (sub_pos.mpr gap) l₂)
  refine ⟨A+B+C+1,?_⟩
  intro n hn
  obtain ⟨D,size,lower⟩ := many n (by omega)
  let X := confined cut n (n+⌈c*n⌉₊) D
  let Y := (targets Q cut n ⌈c*n⌉₊).filter fun y => width y ≤ n+D
  have cnt : X.card ≤ (failures Q cut n).card + (n+1)^2*Y.card :=
    target_cover (t:=⌈c*n⌉₊) X Y (fun _ hx => (mem_confined.mp hx).1)
      (fun x hx i hi mem => Finset.mem_filter.mpr ⟨mem,(mem_confined.mp hx).2 i hi⟩)
  rw [lt_div_iff₀ l₂] at lower
  have fail := cap n (by omega)
  rw [score,div_le_iff₀ l₂] at fail
  have overhead := slack n (by omega)
  norm_num at overhead
  have piece (a : ℝ) (ha : a ≤ max r s) :
      3*log ((n:ℝ)+2) ≤ (n:ℝ)*(p-a)*log 2 := by
    rw [mul_assoc]
    exact overhead.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (sub_le_sub_left ha _) l₂.le) (Nat.cast_nonneg n))
  have l := log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ (n:ℝ)+2 by simp)
  change (n:ℝ)*p*log 2 < log (1+(X.card:ℝ)) at lower
  obtain ⟨pos,price⟩ := target_log (by omega) cnt (by linarith [piece r (le_max_left _ _)])
  refine ⟨Y,by exact_mod_cast pos,?_,?_⟩
  · rw [le_div_iff₀ l₂]
    linarith [piece s (le_max_right _ _)]
  · intro y hy
    obtain ⟨hit,w⟩ := Finset.mem_filter.mp hy
    have le : (width y:ℝ) ≤ n+(D:ℝ) := by exact_mod_cast w
    exact ⟨(target_witness hit).1,by linarith,hit⟩

namespace Lookahead

/-- An adaptive minimum comparison with failure rate below the curve
spends more than c n ticks on exponentially many inputs between n and
(1+c+γ)n bits, for each sufficiently large n. -/
theorem adaptive_curve {d : ℕ → ℕ} {cut : ℕ} {c r s γ : ℝ}
    (hc : 0 < c) (hp : (1+c)*freq < 1) (hr : r < rate c)
    (upper : ∃ U : ℕ, ∀ n ≥ U, score (adaptive d) cut n ≤ (n:ℝ)*r)
    (hs : s < rate c) (pg : 0 < γ) :
    ∃ U : ℕ, ∀ n ≥ U, ∃ Y : Finset ℕ, 0 < Y.card ∧
      (n:ℝ)*s ≤ log (Y.card:ℝ) / log 2 ∧
      ∀ y ∈ Y, n ≤ width y ∧ (width y:ℝ) ≤ (1+c+γ)*n ∧ c*n < d y := by
  obtain ⟨U,bound⟩ := target_curve hc hp hr upper hs pg
  refine ⟨U,?_⟩
  intro n hn
  obtain ⟨Y,pos,large,h⟩ := bound n hn
  refine ⟨Y,pos,large,?_⟩
  intro y hy
  obtain ⟨left,right,hit⟩ := h y hy
  have need := target_cost (Q:=adaptive d) d (fun x y _ => adaptive_cert d x y) hit
  exact ⟨left,right,(Nat.le_ceil (c*n)).trans_lt (Nat.cast_lt.mpr need)⟩

end Lookahead
end SmallMachineRank.Entropy
