import Count
import Scale

/-!
# Endpoint estimates on a family of actual orbit segments

Fix the marker suffixes and the available fraction of steered high words.
Choose the digit slack to make the two marginal laws sufficiently accurate.
The uniform additive error is fixed before the precision of the growth estimate.
-/

namespace Collatz.Arctic.Heads
open MinIdeal Classical SmallMachineRank.HeadCount CollatzDescent

private theorem transfer {X : Finset ℕ} {P Q : ℕ → Prop} {a b : ℝ}
    (h : Fraction X P a) (le : b ≤ a) (imp : ∀ x ∈ X, P x → Q x) : Fraction X Q b := by
  refine (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)).trans (h.trans ?_)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right X imp)

/-- Every admissible endpoint in the band has the required length and
score on the same large set of high words. -/
theorem end_selection (D r g s₀ K P n : ℕ) (A : Interp D) (u c : Fin D → Arc)
    {I : Set (BRel (Fin D))} (hI : IsMinIdeal (Mon (B0 A) (B1 A)) I)
    {E : BRel (Fin D)} (hEI : E ∈ I) (hE : E * E = E) (us : Word)
    (hus : IsDigits us) (hUs : suppRel (ev A us) = E)
    (G : ℕ → Prop) (α : ℝ) (y z : Fin r → Word) (hy : ∀ j, IsDigits (y j))
    (hmin : ∀ (j : Fin r) (x : ℕ) (pre : Word), 0 < x → G x →
      binTail x = pre ++ y j ++ us ++ z j →
      α ≤ alphaZ hE A c (z j) (cfgOf A hE (y j) (suppF (vecAfter u A pre))))
    (p τ L : ℕ) (_hp : p < 2^g) (hg : r ≤ g) (ht : 1 ≤ τ) (ht' : τ < 2^K)
    (hn : 24 ≤ n)
    (hz : ∀ j : Fin r, bitsMSB (g-j.val) (CollatzDescent.iterate p j.val % 2^(g-j.val)) =
      y j ++ us ++ z j)
    (η : ℚ) (hη : 0 < η) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k m s F : ℕ,
      k₀ ≤ k → 8*k ≤ m → m ≤ 11*k → 2^(m+⌈η*k⌉₊) ≤ 3^s → s ≤ m →
      n*k ≤ F → F ≤ n*k+P → ∀ x : ℕ → ℕ,
      (∃ e : ℕ → ℕ, ∀ j ≤ g,
        let Q : ℕ := 3^(s₀+s+oddCount p j)
        e j < Q ∧ ∀ v : ℕ, atTime (x v) (g+m+j) =
          finish F τ (e j) Q (CollatzDescent.iterate p j % 2^(g-j)) (g-j) v) →
      Fraction (Finset.range (2^F)) (fun v => ∀ i, i < r → G (atTime (x v) (g+m+i)) →
        let Y := atTime (x v) (g+m+i)
        ((K-1+F+g+m+g : ℕ):ℝ) + (η:ℝ)/2*k ≤ lenT Y ∧ lenT Y ≤ (n+36)*k ∧
        ScoreBound u A c G α ε C Y) (1 - 1/(4*2^L)) := by
  let budget : ℝ := 1/(4*2^L)
  let δ : ℝ := budget / (2*(r+1))
  have hbudget : 0 < budget := by unfold budget; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Δ,hu⟩ := exists_nat_gt (3/δ)
  have hΔ : 3 / (2:ℝ)^Δ ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have large : (Δ:ℝ) ≤ 2^Δ := by exact_mod_cast (Nat.lt_two_pow_self (n := Δ)).le
    linarith only [(div_lt_iff₀ hδ).mp hu, mul_le_mul_of_nonneg_left large hδ.le]
  obtain ⟨C,_,est⟩ := simultaneous A u c hI hEI hE us hus hUs G α K Δ y z hy hmin
  refine ⟨C,?_⟩
  intro ε hε
  let ε' := min ε δ
  have hε' : 0 < ε' := lt_min hε hδ
  have small : (r:ℝ)*(δ+ε') ≤ budget := by
    have eq : 2*((r:ℝ)+1)*δ = budget :=
      mul_div_cancel₀ _ (by positivity : 2*((r:ℝ)+1) ≠ 0)
    have err := mul_le_mul_of_nonneg_left (show ε' ≤ δ from min_le_right _ _)
      (Nat.cast_nonneg (α := ℝ) r)
    linarith only [eq,err,hδ]
  obtain ⟨W,event⟩ := est ε' hε'
  obtain ⟨k₀,enough⟩ := scale r g s₀ K P W Δ n δ η hδ hη hΔ hn
  refine ⟨k₀+W,?_⟩
  intro k m s F hk hm hm' exp hs hF hF' x input
  obtain ⟨e,orbit⟩ := input
  let q (j : Fin r) := 3^(s₀+s+oddCount p j.val)
  let suffix (j : Fin r) := CollatzDescent.iterate p j.val % 2^(g-j.val)
  have fits (j : Fin r) : j.val ≤ g := le_trans j.isLt.le hg
  have sizes := fun j : Fin r => enough k m s F (oddCount p j.val) (by omega)
    hm hm' exp hs hF hF' ((oddCount_le _ _).trans j.isLt.le)
  choose b blocks using fun j : Fin r => (sizes j).1
  have hWF : W ≤ F := by
    have : k ≤ n*k := Nat.le_mul_of_pos_left k (by omega)
    omega
  have full : Fraction (Finset.range (2^F)) (fun _ => True) 1 := by simp [Fraction]
  have all := event F τ suffix (fun j => g-j.val) (fun j => e j.val) q b
    (fun _ => True) δ 1 ht ht' hWF (by
      intro j
      obtain ⟨hw,hb,hb',htv⟩ := blocks j
      exact ⟨Nat.mod_lt _ (by positivity),hz j,hw,(orbit j.val (fits j)).1,
        three_pow_mod_two _,hb,hb',htv⟩) full
  refine transfer all (sub_le_sub_left small 1) ?_
  intro v hv hit i hi _
  let j : Fin r := ⟨i,hi⟩
  obtain ⟨he,eq⟩ := orbit i (fits j)
  have size := (sizes j).2 τ (e i) (suffix j) i v ht ht' he (fits j)
    (Nat.mod_lt _ (by positivity)) (Finset.mem_range.mp hv)
  rw [eq v]
  refine ⟨size.1,size.2,?_⟩
  intro good V val
  have low := hit.2 j good V val
  have sub : α-ε ≤ α-ε' := sub_le_sub_left (min_le_left _ _) _
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right sub (Nat.cast_nonneg _)) le_rfl) low

end Collatz.Arctic.Heads
