import LatticeReplayWitness
import LatticeNegativeSearch
import LatticeLongCuts
import LatticeCounts

/-! From any successful replay to a count in all dimensions.
The computational assumptions are explicit inputs to the theorem. -/
namespace Lattice2465.Replay

variable {n : Nat} {z : Fin n → Int} {j : Fin n} {c : Config}
variable {t : Nat} {rs : List Label}

private def Hits (c : Config) (z : Fin n → Int) : Prop :=
  ∃ d, d < c.p ∧ ∃ xs ∈ c.reps, Supports (orbit z d) xs

private theorem leaf_sound (gt : 1 < c.p) (h : Ready c z j)
    (rep : Tracks z j t rs) (yes : leaf c (activeCount z t) rs = true) : Hits c z := by
  let occurs := fun r : Label => decide (∃ i, z i = r.origin)
  let sub := rs.filter occurs
  have subRep : Tracks z j t sub := by
    intro i nz
    obtain ⟨r, mem, eq, rest⟩ := rep i nz
    exact ⟨r, List.mem_filter.mpr ⟨mem, decide_eq_true ⟨i, eq.symm⟩⟩, eq, rest⟩
  have support : Supports z (sub.map (·.origin)) := by
    intro x nz
    rw [List.mem_map]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨r, mem, eq, _⟩ := subRep i nz
      exact ⟨r, mem, eq⟩
    · rintro ⟨r, mem, rfl⟩
      exact of_decide_eq_true (List.mem_filter.mp mem).2
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).2 sub
    (selections_filter occurs rs)
  apply NegativeSearch.visit h.least gt support
  simpa only [subRep.possible h, subRep.covered, Bool.not_true, Bool.false_or] using ok

private theorem children {plan : Plan} {l r : Plan → Bool} (ok : both plan l r = true) :
    (∃ a, l a = true) ∧ (∃ e, r e = true) := by
  cases plan with
  | job =>
    rw [both, Bool.and_eq_true] at ok
    exact ⟨⟨_, ok.1⟩, _, ok.2⟩
  | split x y =>
    have step : l x = true ∧ r y = true := Bool.and_eq_true_iff.mp ok
    exact ⟨⟨_, step.1⟩, _, step.2⟩
  | _ => contradiction

private theorem descend (gt : 1 < c.p) (h : Ready c z j)
    (fuel t : Nat) (total : t + fuel = c.p) (rs : List Label) (rep : Tracks z j t rs)
    (plan : Plan) (ok : check c fuel plan t (activeCount z t) rs = true) : Hits c z := by
  induction fuel generalizing t rs plan with
  | zero =>
    rw [check, rep.live h total, Bool.not_true, Bool.false_or] at ok
    exact leaf_sound gt h rep ok
  | succ fuel ih =>
    rw [check, rep.live h total, Bool.not_true, Bool.false_or] at ok
    split at ok
    · exact leaf_sound gt h rep ok
    obtain ⟨⟨a, act⟩, ⟨e, ev⟩⟩ := children ok
    have next := ih (t+1) (by omega) _ (advance_tracks h rep)
    cases choice : allEven (orbit z t) with
    | true =>
      apply next e
      simpa only [activeCount, activeAt, choice, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero] using ev
    | false =>
      apply next a
      simpa only [activeCount, activeAt, choice, Bool.not_false, ↓reduceIte] using act


/-- A checked run covers the actual signed orbits, in every dimension.
The size test is separate from the manifest, so neither an undersized
starting interval nor an incorrect active count can certify a list. -/
theorem counts {plan : Plan} (n : Nat) (gt : 1 < c.p)
    (ha : 0 < c.a) (expands : 2^c.p < 3^c.a)
    (cut : 2^c.p * (c.bound+1)^c.a < (3*(c.bound+1)-1)^c.a)
    (forced : ∀ z : Fin n → Int, Least z c.p → activeCount z c.p = c.a)
    (ok : verify c plan = true) :
    Counts n c.p (c.reps.map fun xs => binom n xs.length).sum := by
  simp only [verify, Bool.and_eq_true] at ok
  apply counts_of_reps n ok.1.2
  intro z h
  have act := forced z h
  have neg : ∃ i, z i < 0 := by
    obtain ⟨i, nz⟩ := h.nonzero gt
    refine ⟨i, Int.lt_of_not_ge (fun nn => ?_)⟩
    have low := affine_lower z i c.p
    rw [act, h.2.1] at low
    have ex := Int.ofNat_lt.mpr expands
    simp only [Int.natCast_pow] at ex
    exact Int.not_lt.mpr low (Int.mul_lt_mul_of_pos_right ex (by omega))
  obtain ⟨s, j, hc, first, range, height⟩ := longHeight h act expands neg
  have nz : orbit z s j ≠ 0 := by
    obtain ⟨i, ne⟩ := (h.shift s).nonzero gt
    have := range i
    omega
  have ready : Ready c (orbit z s) j :=
    ⟨h.shift s, hc, first, range, nz, longStart ha cut first (height 1),
     height, longOdd (h.shift s) hc expands⟩
  obtain ⟨t, _, xs, mem, supp⟩ :=
    descend gt ready c.p 0 (Nat.zero_add _) _ (initial_tracks ready) plan ok.2
  refine ⟨(s+t)%c.p, Nat.mod_lt _ h.1, xs, mem, ?_⟩
  rw [cycle_mod h.2.1, orbit_add]
  exact supp

end Lattice2465.Replay
