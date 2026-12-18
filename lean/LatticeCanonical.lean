import LatticeSupports
import LatticeOrbit

/-! Verify candidate supports independently of the large completeness check.
A catalog lists one phase per orbit. No intermediate phase in a lap may
realize any of the catalog entries at the same period. -/

namespace Lattice2465

theorem mem_periods {p : Nat} : p ∈ periods ↔ Listed p := by
  simp [periods, Listed]

def Canonical {n : Nat} (z : Fin n → Int) (p : Nat) : Prop :=
  ∃ xs ∈ catalog p, Supports z xs

private def phaseOK (p : Nat) (rs : List (List Int)) (xs : List Int) : Bool :=
  (runList xs p == xs) && (List.range p).all fun d =>
    d == 0 || !rs.any (sameValues (runList xs d))

/-- Validate a list of reduced signed orbits of a given period. The empty
support represents the zero tuple. Completeness is a separate obligation. -/
def ValidReps (p : Nat) (rs : List (List Int)) : Bool :=
  decide (0 < p) &&
  rs.all (fun xs => decide (xs.Nodup ∧ (0 : Int) ∉ xs) && phaseOK p rs xs) &&
  decide (rs.Pairwise (fun xs ys => sameValues xs ys = false))

variable {n : Nat} {z : Fin n → Int} {p : Nat} {rs : List (List Int)}

theorem ValidReps.valid (eq : ValidReps p rs = true) (xs : List Int) (hx : xs ∈ rs) :
    xs.Nodup ∧ (0 : Int) ∉ xs := by
  simp only [ValidReps, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at eq
  exact (eq.1.2 xs hx).1

theorem ValidReps.distinct (eq : ValidReps p rs = true) :
    rs.Pairwise (fun xs ys => ¬ ∀ x, x ∈ xs ↔ x ∈ ys) := by
  simp only [ValidReps, Bool.and_eq_true, decide_eq_true_eq] at eq
  apply eq.2.imp
  intro xs ys h e
  have yes : sameValues xs ys = true := same_iff.mpr (fun v _ => e v)
  simp [h] at yes

/-- A catalog entry certifies return and cannot meet any catalog entry
for this period strictly inside the lap. -/
theorem ValidReps.lap (eq : ValidReps p rs = true) (hz : ∃ xs ∈ rs, Supports z xs) :
    orbit z p = z ∧ ∀ d, 0 < d → d < p → ¬ ∃ ys ∈ rs, Supports (orbit z d) ys := by
  obtain ⟨xs, mem, h⟩ := hz
  simp only [ValidReps, Bool.and_eq_true, List.all_eq_true] at eq
  have test := (eq.1.2 xs mem).2
  simp only [phaseOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at test
  refine ⟨(h.returns p).mpr test.1, ?_⟩
  rintro d hd lt ⟨ys, memy, hy⟩
  have no := (test.2 d (List.mem_range.mpr lt)).resolve_left (Nat.ne_of_gt hd)
  have yes : rs.any (sameValues (runList xs d)) = true :=
    List.any_eq_true.mpr ⟨ys, memy, (h.run d).swap.mpr hy⟩
  simp [yes] at no

theorem ValidReps.least (eq : ValidReps p rs = true) (hz : ∃ xs ∈ rs, Supports z xs) :
    Least z p := by
  have h := ValidReps.lap eq hz
  simp only [ValidReps, Bool.and_eq_true, decide_eq_true_eq] at eq
  refine ⟨eq.1.1, h.1, ?_⟩
  intro d hd lt ret
  exact h.2 d hd lt (ret.symm ▸ hz)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem verified : periods.all (fun p => ValidReps p (catalog p)) = true :=
  by decide +kernel

theorem catalog_checked (hp : Listed p) : ValidReps p (catalog p) = true :=
  List.all_eq_true.mp verified p (mem_periods.mpr hp)

theorem catalog_valid (hp : Listed p) (xs : List Int) (hx : xs ∈ catalog p) :
    xs.Nodup ∧ (0 : Int) ∉ xs :=
  ValidReps.valid (catalog_checked hp) xs hx

theorem catalog_distinct (hp : Listed p) :
    (catalog p).Pairwise (fun xs ys => ¬ ∀ x, x ∈ xs ↔ x ∈ ys) :=
  ValidReps.distinct (catalog_checked hp)

theorem Listed.one_lt (hp : Listed p) : 1 < p := by unfold Listed at hp; omega

theorem Canonical.lap (hz : Canonical z p) (hp : Listed p) :
    orbit z p = z ∧ ∀ d, 0 < d → d < p → ¬ Canonical (orbit z d) p :=
  ValidReps.lap (catalog_checked hp) hz

theorem Canonical.least (hz : Canonical z p) (hp : Listed p) : Least z p :=
  ValidReps.least (catalog_checked hp) hz

theorem Canonical.uniquePhase (hz : Canonical z p) (hp : Listed p)
    (t : Nat) (ht : Canonical (orbit z t) p) : orbit z t = z := by
  have h := hz.lap hp
  have lt := Nat.mod_lt t (hz.least hp).1
  rw [← cycle_mod h.1 t] at ht ⊢
  by_cases e : t%p = 0
  · rw [e]; rfl
  · exact False.elim (h.2 (t%p) (by omega) lt ht)

end Lattice2465
