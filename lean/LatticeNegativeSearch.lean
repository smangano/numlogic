import LatticeOrbit
import LatticeSupports

/-!
# Checking all signed returns from a bounded negative phase

A row holds (initial, current) for a possible nonzero coordinate.
An all-even tick discards rows with odd current value. An active tick
requires at least one odd row. At the end of the lap discard every row
that did not return. Only now form subsets, then replay each subset on
its own to check the actual signed dynamics. No bound on the number of
distinct coordinates or on the dimension is assumed.
-/

namespace Lattice2465.NegativeSearch

def initial (m : Nat) : List (Int × Int) :=
  (List.range m).map fun (j : Nat) => (-((j : Int)+1), -((j : Int)+1))

def advance (even : Bool) (rs : List (Int × Int)) : List (Int × Int) :=
  (rs.filter fun r => !even || r.2 % 2 == 0).map fun r =>
    (r.1, branchVal even r.2)

def returning (rs : List (Int × Int)) : List Int :=
  (rs.filter fun r => r.1 == r.2).map Prod.fst

def accepted (p : Nat) (reps : List (List Int)) (xs : List Int) : Bool :=
  tick xs == xs || runList xs p != xs ||
  (List.range p).any fun t => reps.any (sameValues (runList xs t))

def search (p : Nat) (reps : List (List Int)) : Nat → List (Int × Int) → Bool
  | 0, rs => (selections (returning rs)).all (accepted p reps)
  | fuel+1, rs =>
      (rs.all (fun r => r.2 % 2 == 0) || search p reps fuel (advance false rs)) &&
      search p reps fuel (advance true rs)

variable {n p : Nat} {z : Fin n → Int} {reps : List (List Int)}

private def Tracks (z : Fin n → Int) (t : Nat) (rs : List (Int × Int)) : Prop :=
  ∀ i, z i ≠ 0 → (z i, orbit z t i) ∈ rs

private theorem start {m : Nat} (bounds : ∀ i, -(m : Int) ≤ z i ∧ z i ≤ 0) :
    Tracks z 0 (initial m) := by
  intro i nz
  obtain ⟨lo, hi⟩ := bounds i
  have val : -(((-z i - 1).toNat : Int)+1) = z i := by omega
  exact List.mem_map.mpr ⟨(-z i - 1).toNat, List.mem_range.mpr (by omega),
    by simp only [val, orbit]⟩

private theorem nextRows {t : Nat} {rs : List (Int × Int)} (rep : Tracks z t rs) :
    Tracks z (t+1) (advance (allEven (orbit z t)) rs) := by
  intro i nz
  refine List.mem_map.mpr ⟨(z i, orbit z t i), List.mem_filter.mpr ⟨rep i nz, ?_⟩, ?_⟩
  · cases e : allEven (orbit z t) with
    | false => rfl
    | true => simp [(of_decide_eq_true e) i]
  · simp only [orbit, C, branchVal]
    split <;> rfl

private theorem evenOfRows {t : Nat} {rs : List (Int × Int)}
    (rep : Tracks z t rs) (all : rs.all (fun r => r.2 % 2 == 0) = true) :
    allEven (orbit z t) = true := by
  apply decide_eq_true
  intro i
  by_cases e : z i = 0
  · have zero (d : Nat) : orbit z d i = 0 := by
      induction d with
      | zero => exact e
      | succ d ih => rw [orbit, C]; split <;> simp [ih]
    simp [zero]
  · exact beq_iff_eq.mp (List.all_eq_true.mp all _ (rep i e))

private theorem finish {rs : List (Int × Int)} (rep : Tracks z p rs)
    (closed : orbit z p = z) :
    ∃ xs ∈ selections (returning rs), Supports z xs := by
  let occurs := fun x => decide (∃ i, z i = x)
  refine ⟨_, selections_filter occurs (returning rs), ?_⟩
  intro x nz
  rw [List.mem_filter, decide_eq_true_iff]
  constructor
  · rintro ⟨i, rfl⟩
    have mem := rep i nz
    rw [closed] at mem
    exact ⟨List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨mem, beq_iff_eq.mpr rfl⟩, rfl⟩, i, rfl⟩
  · exact fun h => h.2

private theorem visit (h : Least z p) (gt : 1 < p)
    {xs : List Int} (supp : Supports z xs) (ok : accepted p reps xs = true) :
    ∃ d, d < p ∧ ∃ ys ∈ reps, Supports (orbit z d) ys := by
  have no : tick xs ≠ xs := fun e => h.2.2 1 (by decide) gt ((supp.returns 1).mpr e)
  have ret := (supp.returns p).mp h.2.1
  simp [accepted, no, ret, List.any_eq_true] at ok
  obtain ⟨t, lt, ys, mem, eq⟩ := ok
  exact ⟨t, lt, ys, mem, (supp.run t).swap.mp eq⟩

private theorem descend (h : Least z p) (gt : 1 < p) (fuel t : Nat)
    (left : t + fuel = p) (rs : List (Int × Int)) (rep : Tracks z t rs)
    (ok : search p reps fuel rs = true) :
    ∃ d, d < p ∧ ∃ ys ∈ reps, Supports (orbit z d) ys := by
  induction fuel generalizing t rs with
  | zero =>
    have eq : t = p := by omega
    subst t
    obtain ⟨xs, mem, supp⟩ := finish rep h.2.1
    rw [search] at ok
    exact visit h gt supp (List.all_eq_true.mp ok xs mem)
  | succ fuel ih =>
    rw [search, Bool.and_eq_true, Bool.or_eq_true] at ok
    apply ih (t+1) (by omega) _ (nextRows rep)
    cases e : allEven (orbit z t) with
    | true => exact ok.2
    | false => exact ok.1.resolve_left (fun all => Bool.noConfusion (e.symm.trans (evenOfRows rep all)))

theorem complete {m : Nat} (h : Least z p) (gt : 1 < p)
    (phase : ∃ s, ∀ i, -(m : Int) ≤ orbit z s i ∧ orbit z s i ≤ 0)
    (ok : search p reps p (initial m) = true) :
    ∃ t, t < p ∧ ∃ xs ∈ reps, Supports (orbit z t) xs := by
  obtain ⟨s, bounds⟩ := phase
  obtain ⟨t, _, xs, mem, supp⟩ :=
    descend (h.shift s) gt p 0 (Nat.zero_add p) _ (start bounds) ok
  refine ⟨(s+t)%p, Nat.mod_lt _ h.1, xs, mem, ?_⟩
  rw [cycle_mod h.2.1, orbit_add]
  exact supp

end Lattice2465.NegativeSearch
