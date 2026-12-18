import Lattice2465Sound
import LatticeCatalog

/-!
# A periodic tuple reaches one of the catalog checks

The search keeps a superset of the actual coordinates. At a certified leaf
we select exactly the rows whose current values occur in the tuple. All
past witnesses survive this restriction, even if the tuple contains zeros
or multiple copies of a coordinate.
-/

namespace Lattice2465

variable {n : Nat} (c : Cycle n)

private theorem leafValues {t : Nat} {rs : List Row} (rep : Represents c t rs)
    (cert : resolved t (c.a t) rs = true) :
    ∃ xs : List Int, Supports (fun i => (c.v t i : Int)) xs ∧ arrives xs = true := by
  let occurs (r : Row) := decide (∃ i, c.v t i = r.v)
  let sub := rs.filter occurs
  have subRep : Represents c t sub := by
    intro i
    obtain ⟨r, mem, v, bits, saved⟩ := rep i
    exact ⟨r, List.mem_filter.mpr ⟨mem, decide_eq_true ⟨i, v.symm⟩⟩, v, bits, saved⟩
  have nonzero : sub.any (fun r => r.v != 0) = true := by
    obtain ⟨i, hi⟩ := c.attains t
    obtain ⟨r, mem, v, _⟩ := subRep i
    have hx := c.positive t
    exact List.any_eq_true.mpr ⟨r, mem, by simp [v, hi, Nat.ne_of_gt hx]⟩
  refine ⟨rowValues sub, ?_, ?_⟩
  · intro x _
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨r, mem, v, _⟩ := subRep i
      exact List.mem_map.mpr ⟨r, mem, by rw [v]; exact hi⟩
    · intro h
      obtain ⟨r, mem, v⟩ := List.mem_map.mp h
      have used : ∃ i, c.v t i = r.v := of_decide_eq_true (List.mem_filter.mp mem).2
      obtain ⟨i, hi⟩ := used
      exact ⟨i, (congrArg Int.ofNat hi).trans v⟩
  · simp only [resolved, Bool.and_eq_true] at cert
    have accepted := List.all_eq_true.mp cert.2 sub (selections_filter occurs rs)
    simpa only [nonzero, witnesses c subRep, Bool.not_true, Bool.false_or] using accepted

/-- A valid next step of an actual orbit cannot be pruned. If the
classifier succeeds, some finite time has a certified representative. -/
private theorem descend (good : Good c) (fuel t : Nat) (rs : List Row)
    (rep : Represents c t rs)
    (yes : classify (c.x 0 ^ 41) fuel t (c.a t) (c.x t) rs = true) :
    ∃ (u : Nat) (xs : List Int), Supports (fun i => (c.v u i : Int)) xs ∧ arrives xs = true := by
  induction fuel generalizing t rs with
  | zero => contradiction
  | succ fuel ih =>
    rw [classify, Bool.or_eq_true, Bool.and_eq_true] at yes
    rcases yes with cert | ⟨ha, he⟩
    · exact ⟨t, leafValues c rep cert⟩
    cases h : c.active t with
    | true =>
      obtain ⟨i, odd⟩ := (c.branch t).mp h
      obtain ⟨r, mem, v, _, _⟩ := rep i
      have witness : rs.any (fun z => z.v % 2 == 1) = true :=
        List.any_eq_true.mpr ⟨r, mem, by simp [v, odd]⟩
      have hh : enough (c.x 0 ^ 41) (c.x (t+1)) (t+1) (c.a (t+1)) = true :=
        decide_eq_true (cancel (good.2.2 (t+1)))
      apply ih (t+1) _ (upRep c rep h)
      simp only [c.count t, c.maxstep t, h, ↓reduceIte] at hh ⊢
      simpa only [witness, hh, Bool.not_true, Bool.false_or] using ha
    | false =>
      have ht : t ≠ 0 := by
        intro hz
        subst t
        simp [good.1] at h
      obtain ⟨i, hi⟩ := c.attains t
      have even : c.x t % 2 = 0 := by
        have ne : c.x t % 2 ≠ 1 := by
          intro odd
          have := (c.branch t).mpr ⟨i, by rw [hi, odd]⟩
          simp [h] at this
        omega
      have newRep := downRep c rep h
      have hw := witnesses c newRep
      apply ih (t+1) _ newRep
      simp only [c.count t, c.maxstep t, h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hw ⊢
      simpa [ht, even, hw] using he

/-- The computed sweep covers every nonzero cycle whose all-even
fraction is at least 24/65, in arbitrary dimension and at any period. -/
theorem reachesRows (sweep : classSweep = true) (z : Fin n → Int) (p : Nat)
    (hp : 0 < p) (closed : orbit z p = z) (ratio : 24*p ≤ 65*evenCount z p)
    (nz : ∃ i, z i ≠ 0) :
    ∃ (t : Nat) (xs : List Int), Supports (orbit z t) xs ∧ arrives xs = true := by
  obtain ⟨d, s, good, agrees⟩ := highPhase z p hp closed ratio nz
  unfold classSweep at sweep
  have each := List.all_eq_true.mp sweep
  have rootOk : classRoot (d.x 0) = true :=
    each (Task.spawn (fun _ => classRoot (d.x 0)))
      (List.mem_map.mpr ⟨d.x 0, List.mem_range.mpr (Nat.lt_succ_of_le good.2.1), rfl⟩)
  have start := descend d good 2300 0
  rw [d.count0] at start
  have initial : Represents d 0 ((List.range (d.x 0+1)).map (fun v => ⟨v,0,0⟩)) := by
    intro i
    refine ⟨⟨d.v 0 i, 0, 0⟩, ?_, rfl, rfl, ?_⟩
    · exact List.mem_map.mpr ⟨d.v 0 i, List.mem_range.mpr (Nat.lt_succ_of_le (d.upper 0 i)), rfl⟩
    · omega
  obtain ⟨u, xs, support, arrivesAt⟩ := start _ initial rootOk
  refine ⟨s+u, xs, ?_, arrivesAt⟩
  rw [← funext (agrees u)]
  exact support

end Lattice2465
