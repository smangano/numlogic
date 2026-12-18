import LatticeMoreCounts
import LatticeNegativeSearch

/-!
# The three nontrivial short negative catalogs

These lists are untrusted candidates. The kernel checks their periods and
separation. Completeness uses both a nonnegative classification and the
bounded negative search. The two checks are hypotheses of extra_of_checks.
-/

namespace Lattice2465

def extraCatalog : Nat → List (List Int)
  | 3 => [[-10], [-6,-10], [-4,-10], [-4,-6], [-4,-6,-10]]
  | 11 => [[-136], [-60,-76]]
  | 19 =>
    [[-2080,-2256], [-1504,-1846], [-1440,-1612], [-1324,-1612], [-1000,-1048],
     [-838,-1126], [-684,-2080], [-640,-892], [-640,-852], [-540,-676], [-526,-582],
     [-492,-616], [-456,-958], [-456,-652], [-438,-670],
     [-1324,-1440,-1612], [-748,-864,-960], [-684,-972,-2080], [-640,-748,-892],
     [-576,-748,-892], [-576,-640,-892], [-414,-438,-670], [-406,-576,-838],
     [-406,-438,-702], [-406,-424,-616], [-384,-406,-424], [-364,-748,-892],
     [-328,-456,-526],
     [-576,-640,-748,-892], [-364,-640,-748,-892], [-364,-576,-748,-892],
     [-364,-576,-640,-892], [-364,-576,-640,-748,-892]]
  | _ => []

def extraSweep (p : Nat) : Bool :=
  NegativeSearch.search p (extraCatalog p) p (NegativeSearch.initial (extraLimit p))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem extra_valid {p : Nat} (hp : p = 3 ∨ p = 11 ∨ p = 19) :
    ValidReps p (extraCatalog p) = true := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem extra_of_checks {p : Nat} (n : Nat) (hp : p = 3 ∨ p = 11 ∨ p = 19)
    (pos : classSweep = true) (neg : extraSweep p = true) :
    Counts n p ((extraCatalog p).map fun xs => binom n xs.length).sum := by
  apply counts_of_reps n (extra_valid hp)
  intro z h
  have gt : 1 < p := by omega
  have negative : ∃ i, z i < 0 := by
    apply Classical.byContradiction
    intro no
    have nn (i : Fin n) : 0 ≤ z i := Int.le_of_not_gt (fun lt => no ⟨i, lt⟩)
    have list := (short_classification pos h nn (h.nonzero gt) (by omega)).1
    unfold Listed at list
    omega
  exact NegativeSearch.complete h gt (smallNegativeTight z hp h.2.1 negative) neg

theorem extraThree : extraSweep 3 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem extraEleven : extraSweep 11 = true := by decide +kernel

theorem counts_three_of_sweep (pos : classSweep = true) (n : Nat) :
    Counts n 3 (n + 3*binom n 2 + binom n 3) := by
  have size : ((extraCatalog 3).map fun xs => binom n xs.length).sum =
      n + 3*binom n 2 + binom n 3 := by
    simp only [extraCatalog, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
      List.sum_cons, List.sum_nil, Nat.reduceAdd, binom_one]
    omega
  exact size ▸ extra_of_checks n (.inl rfl) pos extraThree

theorem counts_eleven_of_sweep (pos : classSweep = true) (n : Nat) :
    Counts n 11 (n + binom n 2) := by
  simpa [extraCatalog] using extra_of_checks n (.inr (.inl rfl)) pos extraEleven

private theorem nineteenSum (f : Nat → Nat) :
    ((extraCatalog 19).map fun xs => f xs.length).sum =
      15*f 2 + 13*f 3 + 4*f 4 + f 5 := by
  simp only [extraCatalog, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil, Nat.reduceAdd]
  omega

theorem counts_nineteen_of_checks (pos : classSweep = true) (neg : extraSweep 19 = true)
    (n : Nat) :
    Counts n 19 (15*binom n 2 + 13*binom n 3 + 4*binom n 4 + binom n 5) := by
  exact (nineteenSum (binom n)) ▸ extra_of_checks n (.inr (.inr rfl)) pos neg

end Lattice2465
