import LatticePeriods
import LatticeSigned
import LatticeMultiplicity

/-!
# Counts of actual integer tuple cycles

The list witnesses the count up to permutation and time translation.
Every entry is itself of the required least period. Starting from any
tuple of that least period, exactly one pair (time in the first lap,
index in the list) matches the tuple up to a coordinate permutation.
-/

namespace Lattice2465

def Counts (n p number : Nat) : Prop :=
  ∃ reps : List (List Int), reps.length = number ∧
    (∀ w ∈ reps, ∃ z : Fin n → Int, List.ofFn z = w ∧ Least z p) ∧
    ∀ z : Fin n → Int, Least z p →
      ∃ t : Nat, t < p ∧ ∃ i : Fin reps.length,
        (List.ofFn (orbit z t)).Perm (reps.get i) ∧
        ∀ s : Nat, s < p → ∀ j : Fin reps.length,
          (List.ofFn (orbit z s)).Perm (reps.get j) → s = t ∧ j = i

variable {n p : Nat} {z : Fin n → Int}

private theorem same_time (listed : Listed p)
    {s t : Nat} (ht : t < p) (le : s ≤ t)
    (a : Canonical (orbit z s) p) (b : Canonical (orbit z t) p) : s = t := by
  by_cases e : s = t
  · exact e
  apply False.elim
  apply (a.lap listed).2 (t-s) (by omega) (by omega)
  rw [← orbit_add, Nat.add_sub_of_le le]
  exact b

private theorem same_index {rs : List (List Int)}
    (sep : rs.Pairwise (fun x y => ¬ x.Perm y)) {i j : Fin rs.length}
    (perm : (rs.get i).Perm (rs.get j)) : i = j := by
  have diff := List.pairwise_iff_getElem.mp sep
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact False.elim (diff i.val j.val i.isLt j.isLt lt perm)
  · exact Fin.ext eq
  · exact False.elim (diff j.val i.val j.isLt i.isLt gt perm.symm)

/-- At each of the four lengths the sign check makes the nonnegative
classification applicable to every signed tuple. -/
theorem counts_of_sweep (checked : classSweep = true) (n : Nat) (hp : Listed p) :
    Counts n p ((catalog p).map (fun xs => binom n xs.length)).sum := by
  obtain ⟨rs, len, sep, sizes, lifts⟩ :=
    count_lifts n (catalog p) (catalog_valid hp) (catalog_distinct hp)
  refine ⟨rs, len, ?_, ?_⟩
  · intro w mem
    obtain ⟨z, hz⟩ := list_realized w (sizes w mem)
    have ready : Canonical z p := (lifts z).mp ⟨w, mem, hz ▸ List.Perm.refl _⟩
    exact ⟨z, hz, ready.least hp⟩
  · intro z h
    have small : p < 149 := by unfold Listed at hp; omega
    obtain ⟨_, t, ht, canon⟩ := short_classification checked h (listedNonneg hp h)
      (h.nonzero hp.one_lt) small
    obtain ⟨w, mw, pm⟩ := (lifts (orbit z t)).mpr canon
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mw
    refine ⟨t, ht, i, pm, ?_⟩
    intro s hs j pm'
    have cs : Canonical (orbit z s) p :=
      (lifts _).mp ⟨rs.get j, List.get_mem _ _, pm'⟩
    have eq : s = t := by
      rcases Nat.le_total s t with le | le
      · exact same_time hp ht le cs canon
      · exact (same_time hp hs le canon cs).symm
    subst s
    exact ⟨rfl, same_index sep (pm'.symm.trans pm)⟩

def periodEightCount (n : Nat) : Nat :=
  5 * binom n 2 + 11 * binom n 3 + 6 * binom n 4 + binom n 5

private theorem eightSum (f : Nat → Nat) :
    ((catalog 8).map (fun xs => f xs.length)).sum =
      5*f 2 + 11*f 3 + 6*f 4 + f 5 := by
  simp only [catalog, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil, Nat.reduceAdd]
  omega

theorem formulas_of_sweep (checked : classSweep = true) (n : Nat) :
    Counts n 2 n ∧ Counts n 5 (binom n 2) ∧ Counts n 8 (periodEightCount n) ∧
      Counts n 46 (binom n 2) := by
  have c2 := counts_of_sweep checked n (show Listed 2 from .inl rfl)
  have c5 := counts_of_sweep checked n (show Listed 5 from .inr (.inl rfl))
  have c8 := counts_of_sweep checked n (show Listed 8 from .inr (.inr (.inl rfl)))
  have c46 := counts_of_sweep checked n (show Listed 46 from .inr (.inr (.inr rfl)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [catalog] using c2
  · simpa [catalog] using c5
  · have size : ((catalog 8).map (fun xs => binom n xs.length)).sum =
        periodEightCount n := by
      exact eightSum (binom n)
    exact size ▸ c8
  · simpa [catalog] using c46

end Lattice2465
