import DepthBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A single exponential cap for comparisons based on binary widths

An all-odd orbit gains L bits within 2L ticks. At the first such gain,
a comparison depending only on the two widths would also have to accept
the corresponding pair of words consisting entirely of ones.
-/

namespace SmallMachineRank.Depth
open SmallMachineRegular (width width_pos)
open SmallMachineU (mersenne_width_input)
open SmallMachineU.EnvelopeLower CollatzDescent CollatzRunDescent

private theorem crosses {x n k : ℕ} (start : width x < n)
    (finish : n ≤ width (iterate x k)) :
    ∃ t, 0 < t ∧ t ≤ k ∧ width (iterate x t) = n := by
  induction k generalizing x with
  | zero => rw [iterate_zero] at finish; omega
  | succ k ih =>
    rw [iterate_succ] at finish
    by_cases lt : width (step x) < n
    · obtain ⟨t,_,le,eq⟩ := ih lt finish
      exact ⟨t+1,by omega,by omega,eq⟩
    · have := step_width x
      exact ⟨1,by decide,by omega,show width (step x) = n by omega⟩

/-- The first 2L steps are odd and 3^(2L) is at least 2^(3L). -/
private theorem gain (L k : ℕ) :
    2*L+k+L ≤ width (iterate (2^(2*L+k)-1) (2*L)) := by
  have power : 2^(3*L) ≤ 3^(2*L) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) L
  rw [pow_add,iterate_two_pow_mul_sub_one _ _ (Nat.two_pow_pos _)]
  have h := width_mono (Nat.sub_le_sub_right (Nat.mul_le_mul_right (2^k) power) 1)
  rw [← pow_add,mersenne_width_input] at h
  omega

private theorem unary {n : ℕ} (hn : 0 < n) :
    ∃ x, 0 < x ∧ width x = n ∧ bits x = List.replicate n true := by
  obtain ⟨x,hx,bx⟩ := of_bits (List.replicate n true) (by
    rw [List.getLast?_replicate,ite_eq_right hn.ne'])
  exact ⟨x,hx,by rw [← bits_length,bx,List.length_replicate],bx⟩

/-- The cap does not depend on how many width-based ranks are used. -/
theorem width_cap {rs : List Rank} {Q r : ℕ} (hq : 0 < Q) (budget : per Q rs)
    (w : ∀ R ∈ rs, WidthBased R) (cover : Covers rs r) : r < 2 * Nat.lcmUpto Q := by
  let L := Nat.lcmUpto Q
  let a := 2*L + 2*Q^2
  let x := 2^a-1
  have pos : 0 < L := Nat.lcmUpto_pos Q
  have large : 2*Q^2 ≤ a := Nat.le_add_left _ _
  have ha : 0 < a := lt_of_lt_of_le (by positivity) large
  have wx : width x = a := mersenne_width_input a
  obtain ⟨t,ht,le,wy⟩ := crosses (show width x < a+L by omega) (gain L (2*Q^2))
  have hx : 0 < x := width_pos.mp (by omega)
  have hy : 0 < iterate x t := width_pos.mp (by omega)
  have diff : width x ≠ width (iterate x t) := by omega
  apply Nat.lt_of_not_ge
  intro cap
  obtain ⟨R,mem,hit⟩ := cover x t hx ht (le.trans cap) (fun eq => diff (congrArg width eq))
  obtain ⟨u,hu,wu,bu⟩ := unary ha
  obtain ⟨v,hv,wv,bv⟩ := unary (show 0 < a+L by omega)
  have cmp := w R mem x _ u v hx hy hu hv diff (wx.trans wu.symm) (wy.trans wv.symm) hit
  obtain ⟨⟨reader,ok⟩,wf,tr⟩ := R.ok
  have bound := budget R mem
  exact Tail.rejects_quadratic (p := []) reader ok wf tr
    ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left bound 2)).trans large) pos
    (fun d hd cap => divides_lcm hd (cap.trans bound)) hu hv bu bv cmp

def byWidth (Q : ℕ) (rs : List Rank) : Prop :=
  per Q rs ∧ ∀ R ∈ rs, WidthBased R

theorem width_range (M : ℕ) (hm : 0 < M) :
    Nat.lcmUpto M - 1 ≤ depth (byWidth (3*M)) ∧
    depth (byWidth (3*M)) < 2 * Nat.lcmUpto (3*M) := by
  have b : BddAbove {r | Can (byWidth (3*M)) r} := by
    apply (bounded (3*M)).mono
    rintro r ⟨rs,h,c⟩
    exact ⟨rs,h.1,c⟩
  have lower : Can (byWidth (3*M)) (Nat.lcmUpto M - 1) :=
    ⟨_,⟨family_per M hm,family_based M⟩,family_covers M⟩
  obtain ⟨rs,h,c⟩ := attained (P := byWidth (3*M)) (Q := 3*M)
    (by simp [byWidth,per]) (fun _ h => h.1)
  exact ⟨le_csSup b lower, width_cap (by omega) h.1 h.2 c⟩

/-- Chebyshev's elementary estimate suffices for the exponential scale. -/
private lemma lcm_exp (n : ℕ) : Nat.lcmUpto n ≤ 2^(8*n) := by
  have cheb := Chebyshev.psi_le_const_mul_self (x := (n:ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at cheb
  have h : Real.log 4 + 4 ≤ 8 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have pos := Nat.lcmUpto_pos n
  have bound : (Nat.lcmUpto n : ℝ) ≤ 2^(8*n) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    apply cheb.trans
    apply (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)).trans
    push_cast
    exact le_of_eq (by ring)
  exact_mod_cast bound

/-- Matching exponential scale for the per-reader budget if an unequal-width
comparison is insensitive to changes to the bits preserving both widths. -/
theorem width_exponential (M : ℕ) (hm : 0 < M) :
    2^M ≤ (M+1)*(depth (byWidth (3*M))+1) ∧
    depth (byWidth (3*M)) < 2^(24*M+1) := by
  obtain ⟨lo,hi⟩ := width_range M hm
  refine ⟨(Chebyshev.two_pow_le_mul_lcmUpto M).trans (Nat.mul_le_mul_left _ (by omega)), ?_⟩
  rw [pow_succ',show 24*M = 8*(3*M) by omega]
  exact hi.trans_le (Nat.mul_le_mul_left _ (lcm_exp _))

end SmallMachineRank.Depth
