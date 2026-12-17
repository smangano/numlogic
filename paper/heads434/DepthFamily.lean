import DepthLower
import DepthPrimes
import SmallMachineRankZeros

/-!
# A family whose exact coverage depth is an lcm minus one

The family shares its two equal-width tests across all moduli. Each prime
through M contributes two orientations of a single width comparison.
The power-of-two path from 2·2^L to 2 certifies the first missed depth L.
-/

namespace SmallMachineRank.Depth
open SmallMachineRegular (width)
open CollatzDescent

private def equal : List Rank :=
  [⟨3, same false, same_makes false⟩, ⟨3, same true, same_makes true⟩]

private def block (m : ℕ) : List Rank :=
  if hm : 0 < m then
    [⟨3*m, widthOrder m false, widthOrder_makes hm false⟩,
     ⟨3*m, widthOrder m true, widthOrder_makes hm true⟩]
  else []

noncomputable def family (M : ℕ) : List Rank := equal ++ (powers M).flatMap block

private theorem equal_iff {x y : ℕ} :
    (∃ R ∈ equal, R.cmp x y) ↔ width x = width y ∧ x ≠ y := by
  simp [equal,same]
  omega

private theorem block_iff {m x y : ℕ} (hm : 0 < m) :
    (∃ R ∈ block m, R.cmp x y) ↔ width x % m ≠ width y % m := by
  simp [block,hm,widthOrder]
  omega

/-- This describes the entire relation covered by the family, even on
pairs that do not occur along a common Collatz trajectory. -/
theorem family_iff (M x y : ℕ) :
    (∃ R ∈ family M, R.cmp x y) ↔
      (width x = width y ∧ x ≠ y) ∨ ∃ d ∈ powers M, width x % d ≠ width y % d := by
  constructor
  · rintro ⟨R,h,c⟩
    rcases List.mem_append.mp h with eq | mod
    · exact .inl (equal_iff.mp ⟨R,eq,c⟩)
    obtain ⟨d,hd,inside⟩ := List.mem_flatMap.mp mod
    exact .inr ⟨d,hd,(block_iff (powers_mem M d hd).1).mp ⟨R,inside,c⟩⟩
  · rintro (eq | ⟨d,hd,diff⟩)
    · obtain ⟨R,h,c⟩ := equal_iff.mpr eq
      exact ⟨R,List.mem_append.mpr (.inl h),c⟩
    obtain ⟨R,h,c⟩ := (block_iff (powers_mem M d hd).1).mpr diff
    exact ⟨R,List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨d,hd,h⟩)),c⟩

theorem family_per (M : ℕ) (hm : 0 < M) : per (3*M) (family M) := by
  intro R mem
  rcases List.mem_append.mp mem with eq | mod
  · simp [equal] at eq
    rcases eq with rfl | rfl <;> dsimp <;> omega
  obtain ⟨d,hd,inside⟩ := List.mem_flatMap.mp mod
  obtain ⟨pos,le⟩ := powers_mem M d hd
  simp [block,pos] at inside
  rcases inside with rfl | rfl <;> dsimp <;> omega

private theorem block_cost (ms : List ℕ) : cost (ms.flatMap block) = 6 * ms.sum := by
  induction ms with
  | nil => simp [cost]
  | cons d ms ih =>
    have c : cost (block d) = 6*d := by
      by_cases h : 0 < d
      · simp [block,h,cost]
        omega
      simp [show d = 0 by omega, block,cost]
    simp only [cost] at c ih ⊢
    rw [List.flatMap_cons,List.map_append,List.sum_append,c,ih,List.sum_cons,Nat.mul_add]

theorem family_cost (M : ℕ) : cost (family M) = 6 + 6*(powers M).sum := by
  have eq := block_cost (powers M)
  unfold cost at eq ⊢
  rw [family,List.map_append,List.sum_append,eq]
  rfl

theorem family_total (M : ℕ) : total (6 + 6*M*Nat.primeCounting M) (family M) := by
  unfold total
  rw [family_cost,← powers_length, Nat.mul_assoc]
  have aux (ds : List ℕ) (h : ∀ d ∈ ds, d ≤ M) : ds.sum ≤ M*ds.length := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have := h d (by simp)
      have := ih (fun e he => h e (List.mem_cons_of_mem _ he))
      rw [List.length_cons,List.sum_cons,Nat.mul_succ]
      omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 6 (aux _ fun d hd => (powers_mem M d hd).2)) _

private lemma detects {M a b : ℕ} (lt : a < b) (close : b ≤ a + (Nat.lcmUpto M - 1)) :
    ∃ d ∈ powers M, a % d ≠ b % d := by
  by_contra! sameMods
  have dvd : Nat.lcmUpto M ∣ b-a :=
    powers_dvd M _ (fun d hd => (Nat.modEq_iff_dvd' lt.le).mp (sameMods d hd))
  have := Nat.le_of_dvd (show 0 < b-a by omega) dvd
  omega

theorem family_covers (M : ℕ) : Covers (family M) (Nat.lcmUpto M - 1) := by
  intro x t _ _ le ne
  rw [family_iff]
  have := width_gap x t
  rcases lt_trichotomy (width x) (width (iterate x t)) with lt | eq | gt
  · exact .inr (detects lt (by omega))
  · exact .inl ⟨eq,ne⟩
  obtain ⟨d,hd,diff⟩ := detects (M := M) gt (by omega)
  exact .inr ⟨d,hd,Ne.symm diff⟩

private theorem halves (L : ℕ) : iterate (2*2^L) L = 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [iterate_succ, pow_succ, ← Nat.mul_assoc, step, ite_eq_left (by simp), Nat.mul_div_cancel _ (by decide)]
    exact ih

/-- The first missed depth is exact for this particular family. -/
theorem family_exact (M r : ℕ) : Covers (family M) r ↔ r < Nat.lcmUpto M := by
  have pos := Nat.lcmUpto_pos M
  constructor
  · intro covers
    by_contra! le
    let L := Nat.lcmUpto M
    have gap : width (2*2^L) = width 2 + L :=
      width_plus (by decide) (Nat.two_pow_pos L) (c := 0)
    have ne : 2*2^L ≠ iterate (2*2^L) L := by
      rw [halves]
      intro eq
      rw [eq] at gap
      change 0 < L at pos
      omega
    have hit := covers _ _ (by positivity) pos le ne
    rw [family_iff, halves, gap] at hit
    rcases hit with eq | ⟨d,hd,diff⟩
    · change 0 < L at pos
      omega
    have dvd : d ∣ L := divides_lcm (powers_mem M d hd).1 (powers_mem M d hd).2
    exact diff (by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dvd,Nat.add_zero,Nat.mod_mod])
  · intro lt x t hx ht cap ne
    exact family_covers M x t hx ht (by omega) ne

/-- On unequal widths the comparison depends only on the two widths.
Comparisons of equal-width words are unrestricted. -/
def WidthBased (R : Rank) : Prop :=
  ∀ x y u v : ℕ, 0 < x → 0 < y → 0 < u → 0 < v → width x ≠ width y →
    width x = width u → width y = width v → R.cmp x y → R.cmp u v

/-- Each of the readers only uses width information between different widths. -/
theorem family_based (M : ℕ) : ∀ R ∈ family M, WidthBased R := by
  intro R mem x y u v _ _ _ _ ne xu yv hit
  rcases List.mem_append.mp mem with eq | mod
  · exact False.elim (ne (equal_iff.mp ⟨R,eq,hit⟩).1)
  obtain ⟨d,hd,inside⟩ := List.mem_flatMap.mp mod
  have pos := (powers_mem M d hd).1
  simp [block,pos] at inside
  rcases inside with rfl | rfl <;> simpa only [widthOrder,xu,yv] using hit

end SmallMachineRank.Depth
