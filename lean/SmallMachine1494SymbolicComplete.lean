import SmallMachine1494SymbolicFilters

/-!
# Completeness of the unrestricted lift tests through depth six

For each live parent state, keep sets of possible (child state, extra
bit) pairs. If two sets at the same parent state are ordered by inclusion,
it suffices to keep the smaller one. The initial set allows either bit.
Each successor set certifies that every one of its pairs has an actual
predecessor in the previous set, and is itself nonempty. Induction on
the remaining word therefore reconstructs a child for every accepted
parent word.

The tables use image(k) from experiments/rigidity1494/symbolic_lifts.py.
The kernel checks the initial condition, the terminal condition, and
every transition, so no subset construction or minimization algorithm
enters the trusted proof. The statement allows both initial bits and
does not assert that the words are genuine paths.
-/

namespace SmallMachine1494Symbolic
open SmallMachineSlow SmallMachine1494Lift

private abbrev Group := Nat × List (Nat × Bit)

private def Covers (child parent : Nat → Tag → Nat) (cd pd : Nat)
    (rows : List Group) : Prop :=
  (0, [(0,0), (0,1)]) ∈ rows ∧
  (∀ t : Tag, parent pd t = pd) ∧
  ∀ g ∈ rows,
    (∃ x ∈ g.2, x.1 ≠ cd) ∧
    ∀ t : Tag, parent g.1 t ≠ pd →
      ∃ h ∈ rows, h.1 = parent g.1 t ∧
        ∀ y ∈ h.2, ∃ x ∈ g.2, ∃ a : Tag,
          parity a = x.2 ∧ child x.1 a = y.1 ∧ projectTag a y.2 = t

private theorem reconstruct {child parent : Nat → Tag → Nat} {cd pd : Nat}
    {rows : List Group} (cover : Covers child parent cd pd rows)
    {w : List Tag} (ok : w.foldl parent 0 ≠ pd) :
    ∃ v r, project v r = w ∧ v.foldl child 0 ≠ cd := by
  suffices aux : ∀ g ∈ rows, w.foldl parent g.1 ≠ pd →
      ∃ v r, project v r = w ∧ ∃ q, (q, initial v r) ∈ g.2 ∧ v.foldl child q ≠ cd by
    obtain ⟨v, r, eq, q, mem, good⟩ := aux _ cover.1 ok
    have start : q = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h <;> exact congrArg Prod.fst h
    exact ⟨v, r, eq, start ▸ good⟩
  clear ok
  induction w with
  | nil =>
    intro g hg _
    obtain ⟨x, mem, good⟩ := (cover.2.2 g hg).1
    exact ⟨[], x.2, rfl, x.1, mem, good⟩
  | cons t w ih =>
    intro g hg good
    change w.foldl parent (parent g.1 t) ≠ pd at good
    have live : parent g.1 t ≠ pd := by
      intro eq
      rw [eq] at good
      apply good
      clear ih good
      induction w with
      | nil => rfl
      | cons a w done => rw [List.foldl_cons, cover.2.1 a, done]
    obtain ⟨h, hh, e, prev⟩ := (cover.2.2 g hg).2 t live
    obtain ⟨v, r, eq, q, mem, pass⟩ := ih h hh (by rwa [e])
    obtain ⟨x, hx, a, bit, edge, tag⟩ := prev _ mem
    refine ⟨a :: v, r, ?_, x.1, ?_, ?_⟩
    · change projectTag a (initial v r) = t at tag
      rw [project, tag, eq]
    · rw [initial, bit]
      exact hx
    · change child x.1 a = q at edge
      rw [List.foldl_cons, edge]
      exact pass

private def groups1 : List Group :=
  [(0, [(0,0), (0,1)]), (1, [(0,1)]),
   (2, [(0,0)])]

private theorem cover1 : Covers step0 step1 1 3 groups1 := by
  unfold Covers
  decide +kernel

theorem accepted_depth1 {w : List Tag} (h : w.foldl step1 0 ≠ 3) : LiftDepth 1 w := by
  obtain ⟨v, r, eq, ok⟩ := reconstruct cover1 h
  exact ⟨v, r, eq, trivial⟩

private def groups2 : List Group :=
  [(0, [(0,0), (0,1)]), (0, [(0,0), (1,1)]),
   (1, [(0,1)]), (1, [(1,1)]),
   (1, [(2,1)]), (2, [(1,0)]),
   (3, [(2,0)]), (4, [(1,1), (2,0)]),
   (6, [(0,0)])]

private theorem cover2 : Covers step1 step2 3 5 groups2 := by
  unfold Covers
  decide +kernel

theorem accepted_depth2 {w : List Tag} (h : w.foldl step2 0 ≠ 5) : LiftDepth 2 w := by
  obtain ⟨v, r, eq, ok⟩ := reconstruct cover2 h
  exact ⟨v, r, eq, accepted_depth1 ok⟩

private def groups3 : List Group :=
  [(0, [(0,0), (0,1)]), (0, [(0,0), (1,1), (2,0)]),
   (0, [(0,0), (1,1), (4,0)]), (0, [(0,0), (1,1), (6,0)]),
   (1, [(1,1)]), (1, [(2,1)]),
   (1, [(4,1)]), (1, [(6,1)]),
   (2, [(1,0)]), (3, [(2,0)]),
   (4, [(1,1), (3,0)]), (6, [(3,1)]),
   (7, [(4,0)]), (8, [(2,0), (6,0)]),
   (9, [(1,1), (6,0)]), (10, [(0,0), (2,0)]),
   (10, [(0,0), (4,0)])]

private theorem cover3 : Covers step2 step3 5 5 groups3 := by
  unfold Covers
  decide +kernel

theorem accepted_depth3 {w : List Tag} (h : w.foldl step3 0 ≠ 5) : LiftDepth 3 w := by
  obtain ⟨v, r, eq, ok⟩ := reconstruct cover3 h
  exact ⟨v, r, eq, accepted_depth2 ok⟩

private def groups4 : List Group :=
  [(0, [(0,0), (0,1)]), (0, [(0,0), (1,1), (2,0)]),
   (0, [(0,0), (1,1), (4,0)]), (0, [(0,0), (1,1), (8,0)]),
   (1, [(0,1), (2,1)]), (1, [(0,1), (8,1)]),
   (1, [(1,1)]), (1, [(2,1), (7,1)]),
   (1, [(2,1), (10,1)]), (1, [(4,1)]),
   (1, [(8,1), (10,1)]), (2, [(1,0)]),
   (3, [(2,0)]), (4, [(2,1)]),
   (5, [(1,1), (3,0)]), (7, [(3,1)]),
   (7, [(8,1)]), (8, [(4,0)]),
   (9, [(6,1)]), (10, [(6,0)]),
   (11, [(2,0), (7,0)]), (12, [(1,1), (8,0)]),
   (13, [(4,0), (9,0)]), (14, [(2,0), (10,0)]),
   (15, [(1,1), (8,0), (10,0)]), (16, [(0,0), (2,0), (10,0)]),
   (16, [(0,0), (4,0)])]

private theorem cover4 : Covers step3 step4 5 6 groups4 := by
  unfold Covers
  decide +kernel

theorem accepted_depth4 {w : List Tag} (h : run4 0 w ≠ 6) : LiftDepth 4 w := by
  obtain ⟨v, r, eq, ok⟩ := reconstruct cover4 h
  exact ⟨v, r, eq, accepted_depth3 ok⟩

private def groups5 : List Group :=
  [(0, [(0,0), (0,1)]), (1, [(0,0), (1,1), (2,0)]),
   (1, [(0,0), (1,1), (5,0), (15,0)]), (1, [(0,0), (1,1), (11,0)]),
   (2, [(1,1)]), (3, [(0,1), (2,1)]),
   (3, [(0,1), (11,1)]), (3, [(2,1), (13,1)]),
   (3, [(2,1), (16,1)]), (3, [(5,1)]),
   (3, [(11,1), (16,1)]), (3, [(12,1)]),
   (4, [(1,0)]), (5, [(4,1)]),
   (6, [(2,0)]), (7, [(2,1)]),
   (7, [(8,1)]), (8, [(4,0)]),
   (9, [(1,1), (3,0)]), (9, [(3,0), (9,1)]),
   (11, [(3,1)]), (11, [(11,1)]),
   (11, [(14,1)]), (12, [(10,0)]),
   (13, [(7,1)]), (13, [(10,1)]),
   (14, [(5,0)]), (15, [(7,0)]),
   (16, [(9,0)]), (17, [(8,0)]),
   (18, [(1,1), (11,0)]), (19, [(3,0)]),
   (20, [(12,0)]), (21, [(2,0), (13,0)]),
   (22, [(1,1), (14,0)]), (23, [(5,0), (15,0)]),
   (24, [(2,0), (16,0)]), (25, [(1,1), (11,0), (16,0)]),
   (26, [(0,0), (2,0), (13,0)]), (26, [(0,0), (5,0)])]

private theorem cover5 : Covers step4 step5 6 10 groups5 := by
  unfold Covers
  decide +kernel

theorem accepted_depth5 {w : List Tag} (h : run5 0 w ≠ 10) : LiftDepth 5 w := by
  obtain ⟨v, r, eq, ok⟩ := reconstruct cover5 h
  exact ⟨v, r, eq, accepted_depth4 ok⟩

private def groups6 : List Group :=
  [(0, [(0,0), (0,1)]), (1, [(1,0), (2,1), (4,0)]),
   (2, [(3,1)]), (3, [(1,1), (4,1)]),
   (3, [(1,1), (8,1), (20,1)]), (3, [(1,1), (9,1)]),
   (3, [(1,1), (17,1)]), (3, [(8,1), (23,1)]),
   (3, [(8,1), (26,1)]), (3, [(17,1), (26,1)]),
   (4, [(3,0)]), (4, [(5,0), (7,0)]),
   (5, [(1,0), (5,1), (8,0), (9,0)]), (5, [(1,0), (5,1), (8,0), (20,0)]),
   (5, [(1,0), (5,1), (9,0), (22,0)]), (5, [(1,0), (5,1), (17,0)]),
   (6, [(7,1)]), (7, [(4,0)]),
   (7, [(8,0)]), (8, [(4,1)]),
   (8, [(14,1)]), (8, [(20,1)]),
   (9, [(7,0)]), (10, [(2,1), (6,0)]),
   (10, [(6,0), (13,1)]), (12, [(6,1)]),
   (12, [(17,1)]), (12, [(21,1)]),
   (12, [(24,1)]), (13, [(2,0)]),
   (13, [(5,0), (13,0)]), (14, [(13,1)]),
   (14, [(19,1)]), (15, [(15,0)]),
   (16, [(11,1)]), (16, [(15,1)]),
   (17, [(9,0)]), (18, [(2,1)]),
   (18, [(9,1)]), (19, [(11,0)]),
   (20, [(13,0)]), (21, [(14,0)]),
   (22, [(5,1), (6,0)]), (23, [(5,0)]),
   (24, [(5,1), (17,0)]), (25, [(8,1)]),
   (26, [(6,0)]), (27, [(18,0)]),
   (28, [(9,1), (25,1)]), (28, [(18,1)]),
   (28, [(22,1)]), (29, [(5,1), (12,0)]),
   (30, [(12,1)]), (31, [(20,0)]),
   (32, [(16,0)]), (33, [(16,1)]),
   (34, [(5,1), (21,0)]), (35, [(22,0)]),
   (36, [(19,0)]), (37, [(8,0), (23,0)]),
   (38, [(5,1), (24,0)]), (39, [(17,0)]),
   (40, [(9,0), (25,0)]), (41, [(8,0), (26,0)]),
   (42, [(5,1), (17,0), (26,0)]), (43, [(1,0), (8,0), (20,0)]),
   (43, [(1,0), (9,0)])]

private theorem cover6 : Covers step5 step6 10 11 groups6 := by
  unfold Covers
  decide +kernel

theorem accepted_depth6 {w : List Tag} (h : run6 0 w ≠ 11) : LiftDepth 6 w := by
  obtain ⟨v, r, eq, ok⟩ := reconstruct cover6 h
  exact ⟨v, r, eq, accepted_depth5 ok⟩

theorem depth6_iff {w : List Tag} : LiftDepth 6 w ↔ run6 0 w ≠ 11 :=
  ⟨depth6_accepted, accepted_depth6⟩

end SmallMachine1494Symbolic
