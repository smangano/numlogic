import LatticePeriodBase

/-!
# Counting tuple representatives with prescribed distinct nonzero entries

A support fixes the order in which to write the distinct nonzero entries.
Take a positive number of copies of each and pad with zeros at the end.
Removing the first copy either deletes the first value from the support or
leaves another copy in the tuple. These disjoint cases give Pascal's rule.
-/

namespace Lattice2465

/-- Binomial coefficients, defined by Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n k + binom n (k+1)

@[simp] theorem binom_one (n : Nat) : binom n 1 = n := by
  induction n <;> simp_all [binom, Nat.add_comm]

private def lifts : Nat → List Int → List (List Int)
  | n, [] => [List.replicate n 0]
  | 0, _::_ => []
  | n+1, x::xs => (lifts n xs ++ lifts n (x::xs)).map (List.cons x)

private theorem lifts_length (n : Nat) (xs : List Int) :
    (lifts n xs).length = binom n xs.length := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [lifts, binom]
  | succ n ih => cases xs <;> simp [lifts, binom, ih]

private def HasValues (w xs : List Int) : Prop :=
  ∀ x, x ≠ 0 → (x ∈ w ↔ x ∈ xs)

private theorem lifts_mem {n : Nat} {xs w : List Int} (h : w ∈ lifts n xs) :
    w.length = n ∧ HasValues w xs := by
  induction n generalizing w xs with
  | zero =>
    cases xs with
    | nil => simp [lifts] at h; simp [h, HasValues]
    | cons => simp [lifts] at h
  | succ n ih =>
    cases xs with
    | nil =>
      rw [lifts, List.mem_singleton] at h
      subst w
      refine ⟨by simp, fun x hx => ?_⟩
      simp [hx]
    | cons x xs =>
      rw [lifts] at h
      obtain ⟨w', mem, rfl⟩ := List.mem_map.mp h
      rcases List.mem_append.mp mem with left | right
      · obtain ⟨len, eq⟩ := ih left
        refine ⟨by simp [len], fun y hy => ?_⟩
        simp [eq y hy]
      · obtain ⟨len, eq⟩ := ih right
        refine ⟨by simp [len], fun y hy => ?_⟩
        simp [eq y hy]

private theorem split_valid {x : Int} {xs : List Int}
    (good : (x::xs).Nodup ∧ (0 : Int) ∉ x::xs) :
    (xs.Nodup ∧ (0 : Int) ∉ xs) ∧ x ≠ 0 ∧ x ∉ xs := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at good
  exact ⟨⟨good.1.2, good.2.2⟩, Ne.symm good.2.1, good.1.1⟩

private theorem lifts_cover {n : Nat} {xs w : List Int}
    (good : xs.Nodup ∧ (0 : Int) ∉ xs) (len : w.length = n) (val : HasValues w xs) :
    ∃ v ∈ lifts n xs, w.Perm v := by
  induction n generalizing xs w with
  | zero =>
    have he := List.eq_nil_of_length_eq_zero len
    subst w
    cases xs with
    | nil => exact ⟨[], by simp [lifts], .refl _⟩
    | cons x xs =>
      have := (val x (split_valid good).2.1).mpr List.mem_cons_self
      contradiction
  | succ n ih =>
    cases xs with
    | nil =>
      have hrep : w = List.replicate (n+1) 0 := by
        apply List.eq_replicate_iff.mpr
        refine ⟨len, fun x hx => ?_⟩
        by_cases h : x = 0
        · exact h
        · have := (val x h).mp hx
          contradiction
      exact ⟨w, by rw [lifts, hrep]; simp, .refl _⟩
    | cons x xs =>
      obtain ⟨good', nz, fresh⟩ := split_valid good
      have member := (val x nz).mpr List.mem_cons_self
      have len' : (w.erase x).length = n := by
        rw [List.length_erase_of_mem member, len]
        rfl
      have parts : ∃ v ∈ lifts n xs ++ lifts n (x::xs), (w.erase x).Perm v := by
        by_cases another : x ∈ w.erase x
        · have same : HasValues (w.erase x) (x::xs) := by
            intro y hy
            by_cases h : y = x
            · subst y
              exact iff_of_true another List.mem_cons_self
            · rw [List.mem_erase_of_ne h, val y hy]
          obtain ⟨v, hv, perm⟩ := ih good len' same
          exact ⟨v, List.mem_append.mpr (.inr hv), perm⟩
        · have smaller : HasValues (w.erase x) xs := by
            intro y hy
            by_cases h : y = x
            · subst y
              exact iff_of_false another fresh
            · rw [List.mem_erase_of_ne h, val y hy]
              simp [h]
          obtain ⟨v, hv, perm⟩ := ih good' len' smaller
          exact ⟨v, List.mem_append.mpr (.inl hv), perm⟩
      obtain ⟨v, hv, perm⟩ := parts
      rw [lifts]
      exact ⟨x::v, List.mem_map.mpr ⟨v, hv, rfl⟩, (List.perm_cons_erase member).trans
        (List.Perm.cons x perm)⟩

private theorem lifts_pairwise (n : Nat) (xs : List Int)
    (good : xs.Nodup ∧ (0 : Int) ∉ xs) :
    (lifts n xs).Pairwise (fun x y => ¬ x.Perm y) := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [lifts]
  | succ n ih =>
    cases xs with
    | nil => simp [lifts]
    | cons x xs =>
      obtain ⟨good', nz, fresh⟩ := split_valid good
      rw [lifts, List.pairwise_map]
      simp only [List.perm_cons, List.pairwise_append]
      refine ⟨ih xs good', ih (x::xs) good, ?_⟩
      intro v hv w hw perm
      have hw' := ((lifts_mem hw).2 x nz).mpr List.mem_cons_self
      exact fresh (((lifts_mem hv).2 x nz).mp (perm.mem_iff.mpr hw'))

/-- A list of supports determines an explicit list of representatives
up to coordinate permutation. Its length is the sum of the corresponding
binomial coefficients in every dimension, including dimensions too small
to contain some of the supports. -/
theorem count_lifts (n : Nat) (X : List (List Int))
    (valid : ∀ xs ∈ X, xs.Nodup ∧ (0 : Int) ∉ xs)
    (distinct : X.Pairwise (fun xs ys => ¬ ∀ x, x ∈ xs ↔ x ∈ ys)) :
    ∃ reps : List (List Int),
      reps.length = (X.map (fun xs => binom n xs.length)).sum ∧
      reps.Pairwise (fun x y => ¬ x.Perm y) ∧
      (∀ w ∈ reps, w.length = n) ∧
      (∀ z : Fin n → Int,
        (∃ w ∈ reps, (List.ofFn z).Perm w) ↔ ∃ xs ∈ X, Supports z xs) := by
  refine ⟨X.flatMap (lifts n), ?_, ?_, ?_, ?_⟩
  · clear valid distinct
    induction X with
    | nil => simp
    | cons x xs ih => simp [lifts_length, ih]
  · induction X with
    | nil => simp
    | cons xs X ih =>
      have head := valid xs List.mem_cons_self
      have tail := fun ys (h : ys ∈ X) => valid ys (List.mem_cons_of_mem _ h)
      obtain ⟨diff, nd⟩ := List.pairwise_cons.mp distinct
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨lifts_pairwise n xs head, ih tail nd, ?_⟩
      intro v hv w hw perm
      obtain ⟨ys, hy, hw⟩ := List.mem_flatMap.mp hw
      apply diff ys hy
      intro x
      by_cases hx : x = 0
      · subst x
        exact iff_of_false head.2 (tail ys hy).2
      · exact ((lifts_mem hv).2 x hx).symm.trans
          (perm.mem_iff.trans ((lifts_mem hw).2 x hx))
  · intro w hw
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hw
    exact (lifts_mem h).1
  · intro z
    constructor
    · rintro ⟨w, hw, perm⟩
      obtain ⟨xs, hxs, h⟩ := List.mem_flatMap.mp hw
      refine ⟨xs, hxs, fun x hx => ?_⟩
      exact List.mem_ofFn.symm.trans (perm.mem_iff.trans ((lifts_mem h).2 x hx))
    · rintro ⟨xs, hxs, support⟩
      have val : HasValues (List.ofFn z) xs :=
        fun x hx => List.mem_ofFn.trans (support x hx)
      obtain ⟨v, hv, perm⟩ := lifts_cover (valid xs hxs) List.length_ofFn val
      exact ⟨v, List.mem_flatMap.mpr ⟨xs, hxs, hv⟩, perm⟩

end Lattice2465
