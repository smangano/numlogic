import D217Facts
import D221Reduction
import SmallMachine40338Prefix

/-!
Specialize Claude's conditional argument to the two eligible residues.
A pair stores the residue and its upper word. Packing lets us use the generated
D2.20 maps and counter directly. The earlier window proof supplies the wait
and the earlier entry proof handles seeds outside the two residues.
This module assumes the depth bound and never imports the old return theorem.
-/

namespace D221
open SmallMachineSlow SmallMachine40338 D220
open SmallMachinePump (run_add)

private theorem packed_good (p : Pair) : onBlock (pack p) := by
  obtain ⟨i,u⟩ := p
  rcases (show ∀ j : Phase, j = 0 ∨ j = 1 by decide) i with rfl | rfl
  · right; change (2+4*u)%4 = 2; omega
  · left; change (1+4*u)%4 = 1; omega

private theorem packed_insert (p : Pair) :
    pack (lower .v p) = insertA (pack p) ∧ pack (lower .w p) = insertB (pack p) := by
  obtain ⟨i,u⟩ := p
  rcases (show ∀ j : Phase, j = 0 ∨ j = 1 by decide) i with rfl | rfl
  · change 2+4*(5+8*u) = insertA (2+4*u) ∧ 1+4*(5+8*u) = insertB (2+4*u)
    simp [insertA, insertB, show (2+4*u)%4 = 2 by omega] <;> omega
  · change 1+4*(2+8*u) = insertA (1+4*u) ∧ 2+4*(3+8*u) = insertB (1+4*u)
    simp [insertA, insertB, show (1+4*u)%4 = 1 by omega] <;> omega

private theorem iter_steps (p : Pair) (t : Nat) : Depth.iter step t p = steps p t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Depth.iter_add, ih]; rfl

private theorem packed_copies (k : Nat) (p : Pair) :
    pack (Depth.iter (lower .w) k p) = Depth.iter insertB k (pack p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Depth.iter, ih, (packed_insert p).2]; rfl

/-- The waiting premise of the reduction, supplied by the 40338 window theorem. -/
theorem wait (p : Pair) : ∃ t, Ending (Depth.iter step t p) ∨
    (∃ y, Depth.iter step t p = lower .v y) ∨ ∃ y, Depth.iter step t p = lower .w y := by
  obtain ⟨t, _, hit, _⟩ := first_event p
  refine ⟨t, ?_⟩
  rw [iter_steps]
  rcases hit with small | block
  · exact .inl small
  obtain ⟨a, y, eq⟩ := (extension_iff _).mp block
  cases a
  · exact .inr (.inl ⟨y, eq⟩)
  · exact .inr (.inr ⟨y, eq⟩)

/-- Any all-tick bound on removable W copies suffices. The bound may depend
on the starting value, and the remainder after removal must be eligible. -/
theorem four_of_depth (bound : ∀ x : Nat, onBlock x → ∃ K : Nat,
    ∀ t k y : Nat, onBlock y → run 40338 x t = Depth.iter insertB k y → k ≤ K)
    (x : Nat) : ∃ t, run 40338 x (t+4) = run 40338 x t := by
  by_cases h0 : x = 0
  · subst x; exact ⟨0, by decide +kernel⟩
  by_cases h3 : x = 3
  · subst x; exact ⟨1, by decide +kernel⟩
  obtain ⟨s, p, start⟩ := entry h0 h3
  have cap (r : Pair) : Depth.DepthBound step (lower .w) r := by
    obtain ⟨K, hK⟩ := bound _ (packed_good r)
    refine ⟨K, fun t k y hit => hK t k _ (packed_good y) ?_⟩
    rw [run_pack, ← iter_steps, hit, packed_copies]
  have ret := Depth.all_return step (lower .v) (lower .w) (fun r => countBits (pack r))
    Ending
    (fun r => pack_inj _ _ (by
      rw [← step_pack, (packed_insert r).1, (packed_insert (step r)).1, ← step_pack]
      exact commuteA _ (packed_good r)))
    (fun r => pack_inj _ _ (by
      rw [← step_pack, (packed_insert r).2, (packed_insert (step r)).2, ← step_pack]
      exact commuteB _ (packed_good r)))
    (fun r => by dsimp only; rw [← step_pack]; exact countDrop _ (packed_good r))
    (fun r => by dsimp only; rw [(packed_insert r).1]; exact chargeA _ (packed_good r))
    (fun r => by dsimp only; rw [(packed_insert r).2]; exact ignoreB _ (packed_good r))
    (fun r small => ⟨0, by rw [Depth.iter, iter_steps, ending_returns r small]⟩)
    wait cap p
  obtain ⟨t, ht⟩ := ret
  rw [← Depth.iter_add, iter_steps, iter_steps] at ht
  exact ⟨s+t, by rw [Nat.add_assoc, run_add _ _ s, run_add _ _ s t, start, run_pack,
    run_pack, ht]⟩

end D221
