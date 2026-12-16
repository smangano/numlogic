import SmallMachineRankHighFlank
import SmallMachineRankShift

/-!
# A high-aligned wait within an additive constant of the seed width

For any map satisfying Growth, a sufficiently long trailing block of
ones both forces width gain and reserves a suffix for pumping.
The short seed hypothesis bounds the digits outside that block.
-/

namespace SmallMachineRank.High
open SmallMachineRegular

/-- At an odd time allow the full one-bit loss from the preceding
even time. This uses only the common Growth conditions. -/
private theorem gain_all {F : Nat → Nat} (growth : Growth F)
    {H W t : Nat} (hH : 0 < H) (le : t ≤ W) :
    width (H*2^W-1) + t/2 ≤ width (Nat.repeat F t (H*2^W-1)) + 1 := by
  have gain := growth.gain (w:=W) (d:=t/2) hH (by omega)
  have after := width_floor growth.unit (Nat.repeat F (2*(t/2)) (H*2^W-1)) (t%2)
  rw [← repeat_add, Nat.div_add_mod] at after
  omega

/-- From time 2q through W−q the iterate has gained q bits and
retains at least q trailing ones. Shift the seed to the last earlier
strict drop. This sacrifices at most 2q−1 ticks and the same number
of bits in the width estimate. -/
theorem linear_of_flank {F : Nat → Nat} {R : Rel} {q C : Nat}
    (growth : Growth F) (tr : Trans R) (hq : 0 < q)
    (fl : ∀ W : Nat, 0 < W → ∃ H : Nat, 0 < H ∧ width (H*2^W-1) ≤ W+C ∧
      ∀ A w : Nat, 0 < A → q ≤ w → width (H*2^W-1)+q ≤ width (A*2^w-1) →
        ¬R (H*2^W-1) (A*2^w-1)) (B N : Nat) (start : width B ≤ N) :
    ∃ z r : Nat, N ≤ width z ∧ N < r ∧ width z < N+C+5*q ∧
      (∀ i, i ≤ r → B < Nat.repeat F i z) ∧
      (∀ d, 0 < d → d ≤ r → ¬R z (Nat.repeat F d z)) := by
  let W := N + 3*q
  have size : W = N + 3*q := rfl
  obtain ⟨H,hH,short,flank⟩ := fl W (by omega)
  let x := H*2^W-1
  let f := fun t => Nat.repeat F t x
  have wide : W ≤ width x := by unfold x; rw [span hH]; omega
  change width x ≤ W+C at short
  have gain (t : Nat) (ht : t ≤ W) : width x + t/2 ≤ width (f t) + 1 :=
    gain_all growth hH ht
  have safe (t : Nat) (ht : t ≤ W) : B < f t := by
    apply Nat.lt_of_not_ge
    intro le
    have := width_mono le
    have := gain t ht
    omega
  have reject (t : Nat) (lo : 2*q ≤ t) (hi : t ≤ W-q) : ¬R x (f t) := by
    obtain ⟨A,hA,shape⟩ := growth.suffix (w:=W) (t:=t) hH (by omega)
    change f t = _ at shape
    -- For odd t, the NEXT even time has gained at least q+1 bits.
    have g : width x + (t+1)/2 ≤ width (f (2*((t+1)/2))) :=
      growth.gain hH (by omega)
    have cap : width (f (2*((t+1)/2))) ≤ width (f t) + (t%2) := by
      have := width_ceiling growth.unit (f t) (t%2)
      unfold f at *
      rw [← repeat_add,show t+t%2 = 2*((t+1)/2) by omega] at this
      exact this
    have wide : width x + q ≤ width (f t) := by omega
    rw [shape] at wide ⊢
    apply flank A _ hA (by omega)
    change width x + q ≤ _
    exact wide
  obtain ⟨i,early,drop,last⟩ := Low.last_before (fun j => R x (f j)) (2*q-1)
  have lo := gain i (by omega)
  have hi : width (f i) ≤ width x + i := width_ceiling growth.unit x i
  refine ⟨f i,W-q-i,by omega,by omega,by omega,?_,?_⟩
  · intro j hj
    unfold f
    rw [← repeat_add]
    exact safe _ (by omega)
  intro d hd cap ranked
  unfold f at ranked
  rw [← repeat_add] at ranked
  have below : R x (f (i+d)) := by
    rcases drop with zero | less
    · subst i
      exact ranked
    exact tr x (f i) (f (i+d)) (width_pos.mp (by omega))
      (Nat.lt_of_le_of_lt (Nat.zero_le _) (safe i (by omega)))
      (Nat.lt_of_le_of_lt (Nat.zero_le _) (safe (i+d) (by omega))) less ranked
  by_cases h : i+d ≤ 2*q-1
  · exact last _ (by omega) h below
  exact reject _ (by omega) (by omega) below

open SmallMachineU.EnvelopeLower

/-- For each target width N at or above the cutoff width there is a
failure of more than N ticks within a fixed additive distance of N.
This applies both to shortcut Collatz and to U via their Growth proofs. -/
theorem linear_wait {q : Nat} {R : Rel} {F : Nat → Nat}
    (growth : Growth F) (D : DFA Bool q)
    (ok : ∀ x y, 0 < x → 0 < y →
      (D.final (scan D D.init (bits x).reverse (bits y).reverse) ↔ R x y))
    (tr : Trans R) (wf : WellFounded (Edge R))
    (B N : Nat) (start : width B ≤ N) :
    ∃ z r : Nat, N ≤ width z ∧ N < r ∧ width z < N+2^q+5*q ∧
      (∀ i, i ≤ r → B < Nat.repeat F i z) ∧
      (∀ d, 0 < d → d ≤ r → ¬R z (Nat.repeat F d z)) :=
  linear_of_flank growth tr (Nat.lt_of_le_of_lt (Nat.zero_le _) D.init.isLt)
    (flank_bound D ok wf) B N start

end SmallMachineRank.High
