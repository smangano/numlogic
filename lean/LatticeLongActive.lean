import LatticeNegative
import LatticePeriods

/-!
# Exact active counts at the last two lengths in ABN Table 1

A negative entry forces the active count to be at least 53 or 65. One
extra active tick makes the lap product bound much sharper. All entries
then lie in [-16,0] or [-19,0] at a common phase. After any active tick
one nonzero residue class modulo three is absent. This cuts the boxes
down further before the support check.

The implication from the two finite checks uses only standard axioms.
The evaluation and the unconditional results are in LatticeLongActiveEval.
-/

namespace Lattice2465

variable {n p : Nat} {z : Fin n → Int}

/-- A puts every entry in residues 0 or 2 modulo 3. Each subsequent E
interchanges residues 1 and 2. -/
private theorem missingResidue (z : Fin n → Int) (t : Nat) (pos : 0 < activeCount z t) :
    ∃ r ∈ ([1, 2] : List Int), ∀ i, orbit z t i % 3 ≠ r := by
  induction t with
  | zero => simp [activeCount] at pos
  | succ t ih =>
    rw [activeCount, activeAt] at pos
    rw [orbit, C]
    cases e : allEven (orbit z t) with
    | false =>
      refine ⟨1, by simp, fun i => ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    | true =>
      simp [e] at pos
      obtain ⟨r, mem, absent⟩ := ih pos
      refine ⟨3-r, ?_, fun i => ?_⟩
      · simp at mem ⊢
        omega
      · have even := (of_decide_eq_true e) i
        have miss := absent i
        simp only [↓reduceIte]
        simp at mem
        omega

private theorem missingAtPhase {s : Nat} (h : Least z p) (pos : 0 < activeCount z p) :
    ∃ r ∈ ([1, 2] : List Int), ∀ i, orbit z s i % 3 ≠ r := by
  have enough : 0 < activeCount z (p + s) := by
    induction s with
    | zero => exact pos
    | succ s ih =>
      rw [← Nat.add_assoc, activeCount]
      omega
  have miss := missingResidue z (p+s) enough
  rw [orbit_add, h.2.1] at miss
  exact miss

private def box (m : Nat) (r : Int) : List Int :=
  ((List.range m).map (fun j : Nat => -((j : Int) + 1))).filter (fun v => v % 3 != r)

private theorem boxSupport {m : Nat} {r : Int} (z : Fin n → Int)
    (bounds : ∀ i, -(m : Int) ≤ z i ∧ z i ≤ 0) (absent : ∀ i, z i % 3 ≠ r) :
    ∃ xs ∈ selections (box m r), Supports z xs := by
  let occurs := fun x => decide (∃ i, z i = x)
  refine ⟨_, selections_filter occurs (box m r), ?_⟩
  intro x nz
  rw [List.mem_filter, decide_eq_true_iff]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨lo, hi⟩ := bounds i
    refine ⟨List.mem_filter.mpr ⟨?_, by simp [absent i]⟩, i, rfl⟩
    exact List.mem_map.mpr ⟨(-z i - 1).toNat, List.mem_range.mpr (by omega), by omega⟩
  · exact fun hv => hv.2

/-- A return at tick 3 rules out either requested least period, even
if this support returns again at tick p. -/
private def boxCheck (p m : Nat) : Bool :=
  ([1, 2] : List Int).all fun r =>
    (selections (box m r)).all fun xs =>
      runList xs 3 == xs || runList xs p != xs

def longActiveCheck : Bool := boxCheck 84 16 && boxCheck 103 19

private theorem excludeBox {m : Nat}
    (h : Least z p) (gt : 3 < p) (pos : 0 < activeCount z p)
    (checked : boxCheck p m = true)
    (phase : ∃ s, ∀ i, -(m : Int) ≤ orbit z s i ∧ orbit z s i ≤ 0) : False := by
  obtain ⟨s, bounds⟩ := phase
  obtain ⟨r, mem, absent⟩ := missingAtPhase (s := s) h pos
  obtain ⟨xs, sub, supp⟩ := boxSupport _ bounds absent
  have shifted := h.shift s
  have ret := (supp.returns p).mp shifted.2.1
  have test := List.all_eq_true.mp (List.all_eq_true.mp checked r mem) xs sub
  have short : runList xs 3 = xs := by simpa [ret] using test
  exact shifted.2.2 3 (by decide) gt ((supp.returns 3).mpr short)

/-- Numerical obligations for a fixed period. The first two tests force
a minimum active count k+1. Another active step would put the entire
tuple in the small box. The two short instances are replay controls. -/
private theorem exactCount (pos : classSweep = true) (h : Least z p)
    (k m : Nat) (gt : 3 < p) (hi : p < 149) (outside : ¬ Listed p)
    (lo : (3 : Int)^k < 2^p)
    (cut : (2 : Int)^p < 3^(k+2) ∧ 2^p * ((m : Int)+1)^(k+2) < (3*(m+1)-1 : Int)^(k+2))
    (ok : boxCheck p m = true) : activeCount z p = k+1 := by
  have negative : ∃ i, z i < 0 := by
    apply Classical.byContradiction
    intro no
    have nn (i : Fin n) : 0 ≤ z i := Int.le_of_not_gt (fun lt => no ⟨i, lt⟩)
    exact outside (short_classification pos h nn (h.nonzero (by omega)) hi).1
  have lower := negativeActiveLower lo h.2.1 negative
  apply Nat.le_antisymm _ lower
  apply Nat.le_of_not_gt
  intro larger
  have phase := smallNegativeOfActive z (k+1) (m+1) (by omega) larger cut h.2.1 negative
  rw [show (1 : Int) - (m+1) = -(m : Int) by omega] at phase
  exact excludeBox h gt (by omega) ok phase

theorem active11_of_sweep (pos : classSweep = true) (h : Least z 11) :
    activeCount z 11 = 7 :=
  exactCount pos h 6 2 (by decide) (by decide) (by unfold Listed; decide)
    (by decide) (by decide) (by decide +kernel)

theorem active19_of_sweep (pos : classSweep = true) (h : Least z 19) :
    activeCount z 19 = 12 :=
  exactCount pos h 11 4 (by decide) (by decide) (by unfold Listed; decide)
    (by decide) (by decide) (by decide +kernel)

theorem active84_of_checks (pos : classSweep = true) (neg : longActiveCheck = true)
    (h : Least z 84) : activeCount z 84 = 53 :=
  exactCount pos h 52 16 (by decide) (by decide) (by unfold Listed; decide)
    (by decide) (by decide) (Bool.and_eq_true_iff.mp neg).1

theorem active103_of_checks (pos : classSweep = true) (neg : longActiveCheck = true)
    (h : Least z 103) : activeCount z 103 = 65 :=
  exactCount pos h 64 19 (by decide) (by decide) (by unfold Listed; decide)
    (by decide) (by decide) (Bool.and_eq_true_iff.mp neg).2

end Lattice2465
