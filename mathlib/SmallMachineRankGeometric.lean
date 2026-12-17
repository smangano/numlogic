import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# A finite union bound for growing windows

A window earns one more factor of two every U ticks until it reaches
K factors. At tick t we charge for t+1 possible odd counts. Sum the
early cost by telescoping in complete blocks of U ticks, and the late
cost by a square. The starting time is independent of the horizon.
-/

namespace SmallMachineRank.Entropy

private def charge (U K t : ℕ) := (t+1)*2^(K-min K (t/U))

private def reserve (U K k : ℕ) := U^2*(2*k+4)*2^(K-k)

/-- A complete block at index k spends at most the difference of
the reserves at k and k+1. -/
private theorem block_cost (U K k : ℕ) (hu : 0 < U) (hk : k < K) :
    (∑ t ∈ Finset.Ico (k*U) ((k+1)*U), charge U K t) +
      reserve U K (k+1) ≤ reserve U K k := by
  have block := Finset.sum_le_card_nsmul (Finset.Ico (k*U) ((k+1)*U))
    (charge U K) ((k+1)*U*2^(K-k)) (by
      intro t ht
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp ht
      have quot : t/U = k := by
        have le := (Nat.le_div_iff_mul_le hu).mpr lo
        have lt := (Nat.div_lt_iff_lt_mul hu).mpr hi
        omega
      rw [charge, quot, Nat.min_eq_right hk.le]
      exact Nat.mul_le_mul_right _ hi)
  rw [Nat.nsmul_eq_mul, Nat.card_Ico,
    show (k+1)*U - k*U = U by rw [Nat.succ_mul, Nat.add_sub_cancel_left]] at block
  apply (Nat.add_le_add_right block _).trans
  unfold reserve
  rw [show K-k = K-(k+1)+1 by omega, Nat.pow_succ]
  exact le_of_eq (by ring)

/-- Sum all complete blocks from A through K−1. -/
private theorem early_cost (U K A : ℕ) (hu : 0 < U) (ha : A ≤ K) :
    (∑ t ∈ Finset.Ico (A*U) (K*U), charge U K t) ≤ reserve U K A := by
  have partial_sum (k : ℕ) (lo : A ≤ k) (hi : k ≤ K) :
      (∑ t ∈ Finset.Ico (A*U) (k*U), charge U K t) + reserve U K k ≤
        reserve U K A := by
    induction k, lo using Nat.le_induction with
    | base => simp
    | succ k lo ih =>
      rw [← Finset.sum_Ico_consecutive _ (Nat.mul_le_mul_right U lo)
        (Nat.mul_le_mul_right U (Nat.le_succ k)), Nat.add_assoc]
      exact (Nat.add_le_add_left (block_cost U K k hu hi) _).trans (ih (by omega))
  exact (Nat.le_add_right _ _).trans (partial_sum K ha (Nat.le_refl K))

/-- Once t/U reaches K, no power of two remains in the charge. -/
private theorem total_cost (U K A T : ℕ) (hu : 0 < U) (ha : A ≤ K) :
    (∑ t ∈ Finset.Icc (A*U) T, charge U K t) ≤ reserve U K A + (T+1)^2 := by
  let I := Finset.Icc (A*U) T
  rw [← Finset.sum_filter_add_sum_filter_not I (fun t => t < K*U)]
  apply Nat.add_le_add
  · refine le_trans ?_ (early_cost U K A hu ha)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro t ht
    obtain ⟨inside, lt⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp inside).1,lt⟩
  · let J := I.filter (fun t => ¬ t < K*U)
    have late := Finset.sum_le_card_nsmul J (charge U K) (T+1) (by
      intro t ht
      obtain ⟨inside, ge⟩ := Finset.mem_filter.mp ht
      have big := (Nat.le_div_iff_mul_le hu).mpr (Nat.le_of_not_gt ge)
      rw [charge, Nat.min_eq_left big, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      exact Nat.succ_le_succ (Finset.mem_Icc.mp inside).2)
    have count : J.card ≤ T+1 :=
      (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    rw [Nat.nsmul_eq_mul] at late
    rw [Nat.pow_two]
    exact late.trans (Nat.mul_le_mul_right _ count)


/-- An explicit (deliberately coarse) starting block. For A = 2R
we use 2^A ≥ R², with one R for the coefficient and the other for
the remaining linear factor. -/
private theorem start_block (U B : ℕ) (hu : 0 < U) :
    ∃ A : ℕ, 32*(B+1) ≤ A*U ∧ 2^(B+5)*U^2*(2*A+4) ≤ 2^A := by
  let C := 2^(B+5)*U^2
  let R := C*8 + 32*(B+1)
  have lo : 32*(B+1) ≤ R := Nat.le_add_left _ _
  refine ⟨R+R, ?_, ?_⟩
  · exact (Nat.le_trans lo (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_right _ hu)
  · have large : C*8 ≤ R := Nat.le_add_right _ _
    have le : R ≤ 2^R := Nat.le_of_lt Nat.lt_two_pow_self
    calc
      _ ≤ C*(8*R) := Nat.mul_le_mul_left C (by omega)
      _ = C*8*R := (Nat.mul_assoc _ _ _).symm
      _ ≤ R*R := Nat.mul_le_mul_right R large
      _ ≤ 2^R*2^R := Nat.mul_le_mul le le
      _ = _ := (Nat.pow_add _ _ _).symm

/-- A uniform starting tick and minimum window budget. Provided the
maximum window K covers the square of the horizon with the indicated
slack, the union of the exclusions costs strictly less than 2^K. -/
theorem budget (U B : ℕ) (hu : 0 < U) :
    ∃ t₀ K₀ : ℕ, 32*(B+1) ≤ t₀ ∧ ∀ T K : ℕ, K₀ ≤ K →
      2^(B+5)*(T+1)^2 ≤ 2^K →
      2^(B+3)*(∑ t ∈ Finset.Icc t₀ T, (t+1)*2^(K-min K (t/U))) < 2^K := by
  obtain ⟨A, big, small⟩ := start_block U B hu
  refine ⟨A*U, A, big, ?_⟩
  intro T K ha late
  have early : 2^(B+5)*reserve U K A ≤ 2^K := by
    unfold reserve
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ small).trans
      (by rw [← Nat.pow_add, Nat.add_sub_of_le ha])
  have all := Nat.mul_le_mul_left (2^(B+5)) (total_cost U K A T hu ha)
  rw [Nat.mul_add] at all
  have loss := all.trans (Nat.add_le_add early late)
  rw [show B+5 = 2+(B+3) by omega, Nat.pow_add 2 2, Nat.mul_assoc] at loss
  change 4*(2^(B+3)*(∑ t ∈ Finset.Icc (A*U) T, charge U K t)) ≤ 2^K + 2^K at loss
  change 2^(B+3)*(∑ t ∈ Finset.Icc (A*U) T, charge U K t) < 2^K
  have pos := Nat.two_pow_pos K
  omega

end SmallMachineRank.Entropy
