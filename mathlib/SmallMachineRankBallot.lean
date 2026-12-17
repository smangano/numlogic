import SmallMachineRankDense
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Max

/-!
# Parity words which never fall below a given slope

Count the words of one Hamming weight by Pascal's identity. Among those
words, at least one in m stays on or above the chord from the origin to
the endpoint. This follows by cutting at a minimum and rotating, without
assuming that a word has m distinct rotations.
-/

namespace SmallMachineRank.Entropy

open Basin

/-- All n-bit words with exactly k odd ticks. -/
def level (n k : ℕ) : Finset (List Bool) :=
  (words n).filter fun w => w.count true = k

@[simp] theorem mem_level {w : List Bool} {n k : ℕ} :
    w ∈ level n k ↔ w.length = n ∧ w.count true = k := by
  simp only [level, Finset.mem_filter, mem_words]

private theorem level_zero (n : ℕ) : level n 0 = {List.replicate n false} := by
  ext w
  rw [mem_level, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl, h⟩
    induction w with
    | nil => rfl
    | cons b w ih =>
      cases b with
      | true => simp [List.count_cons_self] at h
      | false =>
        rw [List.length_cons, List.replicate_succ]
        exact congrArg (List.cons false) (ih (by simpa [List.count_cons] using h))
  · rintro rfl
    simp [List.count_replicate]

private theorem split_level (n k : ℕ) :
    level (n+1) (k+1) = (level n k).image (List.cons true) ∪
      (level n (k+1)).image (List.cons false) := by
  ext w
  cases w with
  | nil => simp
  | cons b w => cases b <;> simp

@[simp] theorem card_level (n k : ℕ) : (level n k).card = n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [level_zero]
    | succ k =>
      have empty : level 0 (k+1) = ∅ := by
        ext w
        simp only [mem_level, Finset.notMem_empty, iff_false]
        rintro ⟨len, cnt⟩
        rw [List.eq_nil_of_length_eq_zero len] at cnt
        simp at cnt
      simp [empty]
  | succ n ih =>
    cases k with
    | zero => simp [level_zero]
    | succ k =>
      have inj (b : Bool) : Function.Injective (List.cons b : List Bool → List Bool) :=
        fun _ _ e => (List.cons.inj e).2
      have dis : Disjoint ((level n k).image (List.cons true))
          ((level n (k+1)).image (List.cons false)) := by
        rw [Finset.disjoint_left]
        intro w h g
        obtain ⟨u,_,hu⟩ := Finset.mem_image.mp h
        obtain ⟨v,_,hv⟩ := Finset.mem_image.mp g
        cases hu.trans hv.symm
      rw [split_level, Finset.card_union_of_disjoint dis,
          Finset.card_image_of_injective _ (inj true),
          Finset.card_image_of_injective _ (inj false),
          ih, ih, Nat.choose_succ_succ]


/-- A minimum relative height along the path. Use positions 1 through m
so that the return rotation is in the range 0 through m−1. The height
at position zero is the same as at m. -/
private theorem min_cut {m p : ℕ} {w : List Bool}
    (hm : 0 < m) (len : w.length = m) (cnt : w.count true = p) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ ∀ k ≤ m,
      p*k + m*(w.take i).count true ≤ p*i + m*(w.take k).count true := by
  let score (j : ℕ) := m*(w.take j).count true + p*(m-j)
  obtain ⟨r, hr, least⟩ := Finset.exists_min_image (Finset.range m)
    (fun j => score (j+1)) (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hm))
  have ri := Finset.mem_range.mp hr
  refine ⟨r+1, by omega, by omega, ?_⟩
  intro k hk
  have below : score (r+1) ≤ score k := by
    cases k with
    | zero =>
      have eq : score 0 = score m := by
        dsimp [score]
        rw [List.take_of_length_le (show w.length ≤ m by omega), cnt]
        simp [Nat.mul_comm]
      rw [eq, ← Nat.sub_add_cancel hm]
      exact least (m-1) (Finset.mem_range.mpr (by omega))
    | succ k => exact least k (Finset.mem_range.mpr (by omega))
  have offset (j : ℕ) (hj : j ≤ m) :
      score j + p*j = m*(w.take j).count true + p*m := by
    dsimp [score]
    rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hj]
  have e₁ := offset (r+1) (by omega)
  have e₂ := offset k hk
  omega

/-- Cut after a minimum and move the initial segment to the end. Before
wrapping, compare with the minimum directly. After wrapping, also use
that the whole word has zero relative height. -/
theorem ballot_rotate {m p : ℕ} {w : List Bool}
    (hm : 0 < m) (hw : w ∈ level m p) :
    ∃ v ∈ level m p, (∀ j ≤ m, p*j ≤ m*(v.take j).count true) ∧
      ∃ r < m, v.drop r ++ v.take r = w := by
  obtain ⟨len,cnt⟩ := mem_level.mp hw
  obtain ⟨i,lo,hi,least⟩ := min_cut hm len cnt
  have hl : (w.drop i).length = m-i := by rw [List.length_drop, len]
  have total : (w.take i).count true + (w.drop i).count true = p := by
    rw [← List.count_append, List.take_append_drop, cnt]
  refine ⟨w.drop i ++ w.take i, mem_level.mpr ⟨?_,?_⟩, ?_, ?_⟩
  · rw [List.length_append, hl, List.length_take, len]
    omega
  · rw [List.count_append, Nat.add_comm, total]
  · intro j hj
    by_cases short : j ≤ (w.drop i).length
    · have h := least (i+j) (by omega)
      have eq : w.take (i+j) = w.take i ++ (w.drop i).take j := by
        conv => lhs; rw [← List.take_append_drop i (w.take (i+j))]
        rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, Nat.add_sub_cancel_left]
      rw [eq, List.count_append, Nat.mul_add p, Nat.mul_add m] at h
      rw [List.take_append_of_le_length short]
      omega
    · have late : (w.drop i).length ≤ j := by omega
      have split : j - (w.drop i).length ≤ i := by omega
      have h := least (j - (w.drop i).length) (by omega)
      have eq : p*j + p*i = p*(j-(w.drop i).length) + p*m := by
        rw [← Nat.mul_add, ← Nat.mul_add]
        congr 1
        omega
      have weight : m*(w.take i).count true + m*(w.drop i).count true = p*m := by
        rw [← Nat.mul_add, total, Nat.mul_comm]
      rw [List.take_append, List.take_of_length_le late, List.take_take,
          Nat.min_eq_left split, List.count_append, Nat.mul_add]
      omega
  · refine ⟨(w.drop i).length, by omega, ?_⟩
    rw [List.drop_left, List.take_left, List.take_append_drop]

/-- The prefix surplus criterion follows from the rational slope p/m.
All power comparisons are performed in natural numbers. -/
theorem surplus_of_slope {m p j c : ℕ} (hm : 0 < m) (grow : 2^m ≤ 3^p)
    (slope : p*j ≤ m*c) : 2^j ≤ 3^c := by
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hm)).mp
  rw [← Nat.pow_mul, Nat.mul_comm j, Nat.pow_mul,
      ← Nat.pow_mul 3, Nat.mul_comm c]
  have h := Nat.pow_le_pow_left grow j
  rw [← Nat.pow_mul 3] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) slope)

/-- At least one in m words of weight p has no prefix with negative
surplus. The map back from a good word and a cut need only be surjective. -/
theorem ballot (m p : ℕ) (hm : 0 < m) (_hp : p ≤ m) (grow : 2^m ≤ 3^p) :
    ∃ S : Finset (List Bool), m.choose p ≤ m*S.card ∧
      ∀ w ∈ S, w.length = m ∧ w.count true = p ∧
        ∀ j ≤ m, 2^j ≤ 3^((w.take j).count true) := by
  classical
  let S := (level m p).filter fun w => ∀ j ≤ m, p*j ≤ m*(w.take j).count true
  have covers : level m p ⊆ ((Finset.range m) ×ˢ S).image
      (fun q => q.2.drop q.1 ++ q.2.take q.1) := by
    intro w hw
    obtain ⟨v,hv,ok,r,hr,rot⟩ := ballot_rotate hm hw
    exact Finset.mem_image.mpr ⟨(r,v), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hr, Finset.mem_filter.mpr ⟨hv,ok⟩⟩, rot⟩
  have many := (Finset.card_le_card covers).trans Finset.card_image_le
  rw [card_level, Finset.card_product, Finset.card_range] at many
  refine ⟨S, many, ?_⟩
  intro w hw
  obtain ⟨weight, slope⟩ := Finset.mem_filter.mp hw
  obtain ⟨len,cnt⟩ := mem_level.mp weight
  exact ⟨len,cnt,fun j hj => surplus_of_slope hm grow (slope j hj)⟩

end SmallMachineRank.Entropy
