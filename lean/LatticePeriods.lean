import LatticeCanonical
import LatticeReach

/-! Period and frequency classification. Every assertion here has the
explicit hypothesis that the stronger finite sweep succeeds. -/
namespace Lattice2465
variable {n : Nat} {z : Fin n → Int} {p : Nat}

/-- Every nonzero cycle above the threshold visits a listed support. -/
theorem hitsCatalog (checked : classSweep = true) (h : Least z p)
    (nz : ∃ i, z i ≠ 0) (freq : 24*p ≤ 65*evenCount z p) :
    Listed p ∧ ∃ s, s < p ∧ Canonical (orbit z s) p := by
  obtain ⟨t, xs, hx, ha⟩ := reachesRows checked z p h.1 h.2.1 freq nz
  simp only [arrives, List.any_eq_true] at ha
  obtain ⟨d, _, q, hq, ys, mem, same⟩ := ha
  have list := mem_periods.mp hq
  have phase : Canonical (orbit z (t+d)) q := by
    rw [orbit_add]
    exact ⟨ys, mem, (hx.run d).swap.mp same⟩
  have e := (h.shift (t+d)).unique (phase.least list)
  subst q
  refine ⟨list, (t+d)%p, Nat.mod_lt _ h.1, ?_⟩
  rw [cycle_mod h.2.1]
  exact phase

/-- The gap is between 46 and 149 on the nonnegative side. -/
theorem short_classification (checked : classSweep = true) (h : Least z p)
    (nn : ∀ i, 0 ≤ z i) (nz : ∃ i, z i ≠ 0) (small : p < 149) :
    Listed p ∧ ∃ s, s < p ∧ Canonical (orbit z s) p :=
  hitsCatalog checked h nz (high_of_short z p h.1 h.2.1 nn nz small)

private theorem even_add (z : Fin n → Int) (s t : Nat) :
    evenCount z (s+t) = evenCount z s + evenCount (orbit z s) t := by
  induction t with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, evenCount, ih, orbit_add, evenCount, Nat.add_assoc]

private theorem even_shift (closed : orbit z p = z) (t : Nat) :
    evenCount (orbit z t) p = evenCount z p := by
  have e := even_add z t p
  rw [Nat.add_comm t, even_add, closed] at e
  omega

private def evenList (xs : List Int) : Nat → Nat
  | 0 => 0
  | d+1 => evenList xs d + (if (runList xs d).all (fun v => v%2 == 0) then 1 else 0)

private theorem supportCount {xs : List Int} (h : Supports z xs) (d : Nat) :
    evenCount z d = evenList xs d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [evenCount, evenList, ih, even_same (h.run d)]

def tableEven : Nat → Nat
  | 2 => 1
  | 5 => 2
  | 8 => 3
  | 46 => 17
  | _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem freqTable :
    (periods.all fun d => (catalog d).all fun xs => evenList xs d == tableEven d) = true :=
  by decide +kernel

theorem classification_of_sweep (checked : classSweep = true)
    (h : Least z p) (nz : ∃ i, z i ≠ 0)
    (cond : 24*p ≤ 65*evenCount z p ∨ ((∀ i, 0 ≤ z i) ∧ p < 149)) :
    Listed p ∧ evenCount z p = tableEven p := by
  have freq : 24*p ≤ 65*evenCount z p := by
    rcases cond with high | ⟨nn, small⟩
    · exact high
    · exact high_of_short z p h.1 h.2.1 nn nz small
  obtain ⟨listed, s, _, xs, mem, hs⟩ := hitsCatalog checked h nz freq
  have ok := List.all_eq_true.mp (List.all_eq_true.mp freqTable p
    (mem_periods.mpr listed)) xs mem
  refine ⟨listed, ?_⟩
  rw [← even_shift h.2.1 s, supportCount hs]
  exact beq_iff_eq.mp ok

end Lattice2465
