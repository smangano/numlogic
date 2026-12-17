import Source
import Endpoint
import FreeCopies

/-!
# Intersecting the four events on the free digits

The steering fraction is at least 2^(-L). Reserve one quarter of it for
each of three exceptional sets, namely bad endpoints, bad windows and
too few copies. The remaining quarter works simultaneously.
-/

namespace Collatz.Arctic.Heads
open Classical SmallMachineRank.Heads

private theorem frac_of_bad {X : Finset ℕ} {P : ℕ → Prop} {e : ℝ}
    (bad : ((X.filter (fun x => ¬ P x)).card : ℝ) ≤ e * X.card) :
    Fraction X P (1-e) := by
  have h : ((X.filter P).card : ℝ) + (X.filter (fun x => ¬ P x)).card = X.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := X) P
  unfold Fraction
  linarith

private theorem combine {X : Finset ℕ} {P Q : ℕ → Prop} {a e : ℝ}
    (p : Fraction X P a) (q : Fraction X Q (1-e)) :
    Fraction X (fun v => P v ∧ Q v) (a-e) := by
  simpa using fraction_inter (r := 1) (Q := fun _ => Q) p (fun _ => q)

private theorem grid_estimate (L M J : ℕ) (δ : ℚ) (hM : 1 ≤ M) (hδ : 0 < δ) :
    ∃ F₀ : ℕ, ∀ F ≥ F₀, Fraction (Finset.range (2^F)) (Grid F M J δ) (1 - 1/(4*2^L)) := by
  let e : ℚ := 1 / (4 * 2^L * M)
  have hM' : 0 < (M : ℚ) := by exact_mod_cast hM
  obtain ⟨N,bad⟩ := win_bad_count J δ e hδ (by unfold e; positivity)
  refine ⟨N*M,?_⟩
  intro F hF
  let cell (i : Fin M) (v : ℕ) := WinClose (bitsMSB F v)
    (i.val * F / M) ((i.val+1) * F / M) J δ
  let X := Finset.range (2^F)
  have each : ∀ i, Fraction X (cell i) (1-(e:ℝ)) := by
    intro i
    apply frac_of_bad
    have div : N ≤ F / M := (Nat.le_div_iff_mul_le hM).mpr hF
    have sum : i.val*F/M + F/M ≤ (i.val+1)*F/M := by
      rw [Nat.succ_mul]
      exact Nat.div_add_div_le_add_div
    have h := bad F (i.val*F/M) ((i.val+1)*F/M) (by omega)
      (sig_upper _ _ _ i.isLt) (by omega)
    unfold cell X
    rw [Finset.card_range]
    exact_mod_cast h
  have main : Fraction X (fun _ => True) 1 := by simp [Fraction]
  have all := fraction_inter main each
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have eq : (M : ℝ) * (e : ℝ) = 1 / (4*2^L : ℝ) := by
    unfold e
    push_cast
    field_simp
  rw [eq] at all
  have eqp : (fun v => True ∧ ∀ i, cell i v) = Grid F M J δ := by
    funext v
    simp [Grid,cell,Fin.forall_iff]
  rw [eqp] at all
  exact all

/-- The remaining proportion is uniform over all steering and endpoint
events of the stated sizes. No independence of events is assumed. -/
theorem sample_fraction {p : Bin} (ne : p ≠ []) (L : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ M J : ℕ, ∀ δ : ℚ, 1 ≤ M → 0 < δ →
    ∃ F₀ : ℕ, ∀ F ≥ F₀, ∀ (P Q : ℕ → Prop),
      2^(F-L) ≤ ((Finset.range (2^F)).filter P).card →
      Fraction (Finset.range (2^F)) Q (1 - 1/(4*2^L)) →
      Fraction (Finset.range (2^F)) (fun v => P v ∧ Q v ∧ Grid F M J δ v ∧
        (∀ x, 0 < x → bitsMSB F v <:+: binTail x → κ * F ≤ copies p ne x)) (1/(4*2^L)) := by
  obtain ⟨κ,positive,free⟩ := free_copies ne
  obtain ⟨A,hA⟩ := free (1/(4*2^L)) (by positivity)
  refine ⟨κ,positive,?_⟩
  intro M J δ hM hδ
  obtain ⟨B,hB⟩ := grid_estimate L M J δ hM hδ
  refine ⟨A+B+L,?_⟩
  intro F hF P Q bound q
  let X := Finset.range (2^F)
  let u := (1:ℝ)/(4*2^L)
  have steer : Fraction X P (4*u) := by
    have size : (4*u) * (X.card : ℝ) = 2^(F-L) := by
      unfold u X
      rw [Finset.card_range]
      push_cast
      rw [show (2:ℝ)^F = 2^(F-L)*2^L by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
      field_simp
    unfold Fraction
    rw [size]
    exact_mod_cast bound
  let copy := fun v => ∀ x, 0 < x → bitsMSB F v <:+: binTail x → κ * F ≤ copies p ne x
  have good : Fraction X copy (1-u) := by
    apply frac_of_bad
    unfold X
    rw [Finset.card_range]
    push_cast
    exact hA F (by omega)
  have h := combine (combine (combine steer q) (hB F (by omega))) good
  change Fraction X _ (4*u-u-u-u) at h
  rw [show 4*u-u-u-u = u by ring] at h
  simpa only [and_assoc] using h

theorem sample {p : Bin} (ne : p ≠ []) (L : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ M J : ℕ, ∀ δ : ℚ, 1 ≤ M → 0 < δ →
    ∃ F₀ : ℕ, ∀ F ≥ F₀, ∀ (P Q : ℕ → Prop),
      2^(F-L) ≤ ((Finset.range (2^F)).filter P).card →
      Fraction (Finset.range (2^F)) Q (1 - 1/(4*2^L)) →
      ∃ v < 2^F, P v ∧ Q v ∧ Grid F M J δ v ∧
        (∀ x, 0 < x → bitsMSB F v <:+: binTail x → κ * F ≤ copies p ne x) := by
  obtain ⟨κ,hκ,many⟩ := sample_fraction ne L
  refine ⟨κ,hκ,?_⟩
  intro M J δ hM hδ
  obtain ⟨N,hN⟩ := many M J δ hM hδ
  refine ⟨N,?_⟩
  intro F hF P Q hp hq
  have h := hN F hF P Q hp hq
  unfold Fraction at h
  have pos : 0 < (1 / (4*2^L : ℝ)) * (Finset.range (2^F)).card := by
    rw [Finset.card_range]
    positivity
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (pos.trans_le h))
  obtain ⟨mem,ok⟩ := @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _ |>.mp hv
  exact ⟨v,Finset.mem_range.mp mem,ok⟩

end Collatz.Arctic.Heads
