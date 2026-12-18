import LatticeNegative
import LatticeOrbit
import LatticeSupports

/-!
# The fixed-period negative check

By `smallNegative`, any return at one of the four listed lengths with
a negative entry visits the box [−9,0]. The support omits zero and
multiplicities. The empty support is harmless because it is fixed.
-/

namespace Lattice2465

private def box : List Int := [-9, -8, -7, -6, -5, -4, -3, -2, -1]

private def signedCheck : Bool :=
  (selections box).all fun xs =>
    tick xs == xs || periods.all (fun d => runList xs d != xs)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem checked : signedCheck = true := by decide +kernel

private theorem inBox {v : Int} (lo : -9 ≤ v) (hi : v ≤ 0) (nz : v ≠ 0) :
    v ∈ box := by
  simp only [box, List.mem_cons, List.not_mem_nil]
  omega

private theorem boxSupport {n : Nat} (z : Fin n → Int)
    (h : ∀ i, -9 ≤ z i ∧ z i ≤ 0) : ∃ xs ∈ selections box, Supports z xs := by
  let occurs := fun v => decide (∃ i, z i = v)
  refine ⟨_, selections_filter occurs box, ?_⟩
  intro v nz
  rw [List.mem_filter, decide_eq_true_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨inBox (h i).1 (h i).2 nz, i, rfl⟩
  · exact fun hv => hv.2

/-- No tuple of least period 2, 5, 8 or 46 has a negative entry. -/
theorem listedNonneg {n : Nat} {z : Fin n → Int} {p : Nat}
    (listed : Listed p) (h : Least z p) : ∀ i, 0 ≤ z i := by
  intro i
  apply Int.le_of_not_gt
  intro neg
  obtain ⟨s, bounds⟩ := smallNegative z p listed h.2.1 ⟨i, neg⟩
  obtain ⟨xs, mem, supp⟩ := boxSupport (orbit z s) bounds
  have shifted := h.shift s
  have returns := (supp.returns p).mp shifted.2.1
  have member : p ∈ periods := by
    simpa [periods, Listed] using listed
  have gt : 1 < p := by unfold Listed at listed; omega
  have test := List.all_eq_true.mp (show (selections box).all _ = true from checked) xs mem
  rw [Bool.or_eq_true] at test
  rcases test with fixed | excluded
  · have eq : tick xs = xs := beq_iff_eq.mp fixed
    exact shifted.2.2 1 (by decide) gt ((supp.returns 1).mpr eq)
  · have bad := List.all_eq_true.mp excluded p member
    simp [returns] at bad

end Lattice2465
