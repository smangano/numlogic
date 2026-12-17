import SmallMachineRankShiftCount
import SmallMachineRankHigh

/-!
# A lower bound on failures from disjoint closed sets

In each nonempty forward-closed set above the cutoff, a minimal element
of any well-founded comparison fails to see a drop at every horizon.
Pairwise disjoint sets give distinct such elements. In particular one
may take the sets of points on distinct periodic orbits. The comparison
need not be transitive or recognized by an automaton.
-/
namespace SmallMachineRank.Entropy
open SmallMachineRegular SmallMachineFiveArithmetic

variable {R : Rel} {cut : ℕ}

/-- The witness stays above the cutoff and never ranks below its
starting value, even beyond its own bit length. -/
theorem closed_minimum (wf : WellFounded (Edge R)) (C : Finset ℕ)
    (nonempty : C.Nonempty) (closed : ∀ x ∈ C, rule false x ∈ C)
    (above : ∀ x ∈ C, cut < x) :
    ∃ z ∈ C, ∀ t : ℕ, cut < Nat.repeat (rule false) t z ∧
      ¬R z (Nat.repeat (rule false) t z) := by
  obtain ⟨z,hz,minimal⟩ := wf.has_min (↑C : Set ℕ) nonempty
  have stays (t : ℕ) : Nat.repeat (rule false) t z ∈ C := by
    induction t with
    | zero => exact hz
    | succ t ih => exact closed _ ih
  refine ⟨z,hz,fun t => ⟨above _ (stays t),?_⟩⟩
  intro drop
  exact minimal _ (stays t) ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (above z hz),
    Nat.lt_of_le_of_lt (Nat.zero_le _) (above _ (stays t)),drop⟩

variable {ι : Type*}

/-- Every set in the family supplies its own member of the failure
count. The prescribed widths may have gaps. -/
theorem cycle_floor_band (wf : WellFounded (Edge R)) (S : Finset ι)
    (C : ι → Finset ℕ) (band : Finset ℕ)
    (separate : (↑S : Set ι).PairwiseDisjoint C)
    (nonempty : ∀ i ∈ S, (C i).Nonempty)
    (closed : ∀ i ∈ S, ∀ x ∈ C i, rule false x ∈ C i)
    (bounds : ∀ i ∈ S, ∀ x ∈ C i, cut < x ∧ width x ∈ band) :
    S.card ≤ ∑ n ∈ band, (failures R cut n).card := by
  have pick (i : S) : ∃ z ∈ C i, z ∈ band.biUnion (failures R cut) := by
    obtain ⟨z,hz,safe⟩ := closed_minimum (cut:=cut) wf (C i)
      (nonempty i i.property) (closed i i.property)
      (fun x hx => (bounds i i.property x hx).1)
    have ok : Fails R cut (width z) z :=
      ⟨rfl,fun t _ => (safe t).1,fun t _ _ => (safe t).2⟩
    exact ⟨z,hz,Finset.mem_biUnion.mpr
      ⟨width z,(bounds i i.property z hz).2,mem_failures.mpr ok⟩⟩
  let f (i : S) := Classical.choose (pick i)
  have hf (i : S) : f i ∈ C i ∧ f i ∈ band.biUnion (failures R cut) :=
    Classical.choose_spec (pick i)
  apply le_trans _ Finset.card_biUnion_le
  rw [← Finset.card_attach]
  apply Finset.card_le_card_of_injOn f (fun i _ => (hf i).2)
  intro i _ j _ eq
  apply Subtype.ext
  by_contra neq
  have dis : Disjoint (C i) (C j) := separate i.property j.property neq
  exact Finset.disjoint_left.mp dis (hf i).1 (eq.symm ▸ (hf j).1)

private theorem width_cap {m x : ℕ} (lt : x < 2^m) : width x ≤ m := by
  have h := width_mono (by omega : x ≤ 2^m-1)
  have e := High.span (by decide : 0 < 1) m
  rw [Nat.one_mul,Nat.sub_self,show width 0 = 0 by decide +kernel,Nat.zero_add] at e
  rwa [e] at h

/-- Count the closed sets with all points in (cut, 2^m). -/
theorem cycle_floor {m : ℕ} (wf : WellFounded (Edge R)) (S : Finset ι)
    (C : ι → Finset ℕ)
    (separate : (↑S : Set ι).PairwiseDisjoint C)
    (nonempty : ∀ i ∈ S, (C i).Nonempty)
    (closed : ∀ i ∈ S, ∀ x ∈ C i, rule false x ∈ C i)
    (bounds : ∀ i ∈ S, ∀ x ∈ C i, cut < x ∧ x < 2^m) :
    S.card ≤ ∑ n ∈ Finset.range (m+1), (failures R cut n).card := by
  apply cycle_floor_band wf S C _ separate nonempty closed
  intro i hi x hx
  obtain ⟨above,lt⟩ := bounds i hi x hx
  exact ⟨above,Finset.mem_range.mpr (Nat.lt_succ_of_le (width_cap lt))⟩

/-- If all points also have a common lower bound 2^k, only bit
lengths k+1 through m enter the sum. -/
theorem cycle_floor_interval {k m : ℕ} (wf : WellFounded (Edge R)) (S : Finset ι)
    (C : ι → Finset ℕ)
    (separate : (↑S : Set ι).PairwiseDisjoint C)
    (nonempty : ∀ i ∈ S, (C i).Nonempty)
    (closed : ∀ i ∈ S, ∀ x ∈ C i, rule false x ∈ C i)
    (bounds : ∀ i ∈ S, ∀ x ∈ C i, cut < x ∧ 2^k ≤ x ∧ x < 2^m) :
    S.card ≤ ∑ n ∈ Finset.Icc (k+1) m, (failures R cut n).card := by
  apply cycle_floor_band wf S C _ separate nonempty closed
  intro i hi x hx
  obtain ⟨above,lo,lt⟩ := bounds i hi x hx
  refine ⟨above,Finset.mem_Icc.mpr ⟨?_,width_cap lt⟩⟩
  have h := width_mono lo
  have e := width_plus (by decide : 0 < 1) (Nat.two_pow_pos k)
  rw [Nat.one_mul,Nat.add_zero,show width 1 = 1 by decide +kernel,Nat.add_comm] at e
  rwa [e] at h

end SmallMachineRank.Entropy
