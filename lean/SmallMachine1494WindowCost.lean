import SmallMachine1494Separation

/-!
# Anticipation needed to recode a deep row of 1494

A local rule on windows of a+1 bits sends a run of j zeros to at least
j-a equal outputs. Uniform recurrence bounds the length of any constant
block in the fixed target row. This applies to any recoding into the
target language, without assuming that the map is onto or invertible.
-/

namespace SmallMachine1494WindowCost
open SmallMachineSlow SmallMachine1494Loop SmallMachine1494Stream
open SmallMachine1494Recurrent SmallMachine1494Separation

variable {x : Rows} {q : Labels}

/-- Every sufficiently long block of the target row contains two
different bits. Take any pair of distinct bits and repeat the prefix
containing both, with a bounded wait. -/
private theorem varied (s : Stream x q) (h : Uniform (x 0)) (i : Nat) :
    ∃ K, ∀ b, ∃ p ≤ K, ∃ r ≤ K, x i (b+p) ≠ x i (b+r) := by
  have different : ∃ p r, x i p ≠ x i r := by
    apply Classical.byContradiction
    intro same
    exact s.no_labels i 0 (fun _ => (0 : Fin 1))
      (fun _ _ _ => ⟨rfl,Classical.byContradiction (fun ne => same ⟨_,_,ne⟩)⟩)
  obtain ⟨p,r,ne⟩ := different
  obtain ⟨d,rep⟩ := uniform_rows s h i 0 (max p r+1)
  refine ⟨d+max p r,fun b => ?_⟩
  obtain ⟨k,le,eq⟩ := rep b
  refine ⟨k+p,by omega,k+r,by omega,fun e => ne ?_⟩
  rw [← Nat.add_assoc,← Nat.add_assoc] at e
  simpa only [Nat.zero_add] using
    (eq p (by omega)).trans (e.trans (eq r (by omega)).symm)

/-- Fix the target row i. Any future-only local rule of anticipation a
on row j whose output belongs to the target orbit closure costs a ≥ j-K.
The same K works for every source row, rule and output sequence. -/
theorem lower (s : Stream x q) (h : Uniform (x 0)) (i : Nat) :
    ∃ K, ∀ (j a : Nat) (v : Sequence), Included v (x i) →
      (∀ m n, Match (x j) (x j) m n (a+1) → v m = v n) → j ≤ a+K := by
  obtain ⟨K,diff⟩ := varied s h i
  refine ⟨K,fun j a v inc code => ?_⟩
  apply Nat.le_of_not_lt
  intro large
  obtain ⟨t,_,z⟩ := zeros s h.recurrent j 0
  obtain ⟨b,copy⟩ := inc t (K+1)
  obtain ⟨p,hp,r,hr,ne⟩ := diff b
  apply ne
  rw [← copy p (by omega),← copy r (by omega)]
  apply code
  intro m hm
  rw [Nat.add_assoc,Nat.add_assoc]
  exact (z _ (by omega)).trans (z _ (by omega)).symm

end SmallMachine1494WindowCost
