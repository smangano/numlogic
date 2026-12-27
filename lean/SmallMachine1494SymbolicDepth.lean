import SmallMachine1494SymbolicPrefix

/-!
# A verified necessary test for four levels of unrestricted lifts

The tables below come from image(1) through image(4) in
experiments/rigidity1494/symbolic_lifts.py. Each list of triples
relates a child automaton state to a projected automaton state and
the extra bit at the current vertex. Check both possible initial bits,
propagate the relation on every child letter, and require acceptance
of the projection whenever the child is accepted. No converse or
minimality of the supplied automata is needed.
-/

namespace SmallMachine1494Symbolic
open SmallMachineSlow SmallMachine1494Lift

private abbrev Triple := Nat × Nat × Bit

private def Checks (child parent : Nat → Tag → Nat) (cd pd : Nat)
    (triples : List Triple) : Prop :=
  (∀ r : Bit, (0, 0, r) ∈ triples) ∧
  ∀ z ∈ triples,
    (z.1 ≠ cd → z.2.1 ≠ pd) ∧
    ∀ (t : Tag) (d : Bit), parity t = z.2.2 →
      (child z.1 t, parent z.2.1 (projectTag t d), d) ∈ triples

private theorem simulate {child parent : Nat → Tag → Nat} {cd pd : Nat}
    {triples : List Triple} (cert : Checks child parent cd pd triples)
    (v : List Tag) (r : Bit) : v.foldl child 0 ≠ cd → (project v r).foldl parent 0 ≠ pd := by
  suffices aux : ∀ q p, (q, p, initial v r) ∈ triples →
      v.foldl child q ≠ cd → (project v r).foldl parent p ≠ pd from
    aux 0 0 (cert.1 _)
  induction v with
  | nil =>
    intro q p mem
    exact (cert.2 _ mem).1
  | cons t ts ih =>
    intro q p mem
    exact ih _ _ ((cert.2 _ mem).2 t (initial ts r) rfl)

private def row (t : Tag) (a b c d : Nat) : Nat :=
  if t.val = 0 then a else if t.val = 1 then b else if t.val = 2 then c else d

private def step0 (_ : Nat) (_ : Tag) : Nat := 0

private def step1 (q : Nat) (t : Tag) : Nat :=
  match q with
  | 0 => row t 0 1 1 2
  | 1 => row t 2 1 1 2
  | 2 => row t 0 3 1 2
  | 3 => row t 3 3 3 3
  | _ => 3

private def triples1 : List Triple :=
  [(0,0,0), (0,0,1), (0,1,1), (0,2,0)]

private theorem sim1 : Checks step0 step1 1 3 triples1 := by
  unfold Checks
  decide +kernel

private def step2 (q : Nat) (t : Tag) : Nat :=
  match q with
  | 0 => row t 0 1 1 2
  | 1 => row t 3 1 1 2
  | 2 => row t 4 5 1 2
  | 3 => row t 6 5 1 5
  | 4 => row t 6 1 1 2
  | 5 => row t 5 5 5 5
  | 6 => row t 0 5 1 2
  | _ => 5

private def triples2 : List Triple :=
  [(0,0,0), (0,0,1), (0,1,1), (0,6,0), (1,0,1), (1,1,1), (1,2,0),
   (1,4,1), (2,0,0), (2,1,1), (2,3,0), (2,4,0), (2,6,0), (3,0,0),
   (3,0,1), (3,1,1), (3,2,0), (3,3,0), (3,4,0), (3,4,1), (3,5,0),
   (3,5,1), (3,6,0), (3,6,1)]

private theorem sim2 : Checks step1 step2 3 5 triples2 := by
  unfold Checks
  decide +kernel

private def step3 (q : Nat) (t : Tag) : Nat :=
  match q with
  | 0 => row t 0 1 1 2
  | 1 => row t 3 1 1 2
  | 2 => row t 4 5 6 2
  | 3 => row t 7 5 1 5
  | 4 => row t 8 1 1 2
  | 5 => row t 5 5 5 5
  | 6 => row t 5 1 5 2
  | 7 => row t 9 5 1 2
  | 8 => row t 10 5 1 5
  | 9 => row t 10 1 1 2
  | 10 => row t 0 5 1 2
  | _ => 5

private def triples3 : List Triple :=
  [(0,0,0), (0,0,1), (0,1,1), (0,10,0), (1,0,1), (1,1,1), (1,2,0),
   (1,4,1), (1,9,1), (2,0,0), (2,1,1), (2,3,0), (2,8,0), (2,10,0),
   (3,4,0), (3,6,1), (4,0,0), (4,1,1), (4,7,0), (4,10,0), (5,0,0),
   (5,0,1), (5,1,1), (5,2,0), (5,3,0), (5,4,0), (5,4,1), (5,5,0),
   (5,5,1), (5,6,1), (5,7,0), (5,7,1), (5,8,0), (5,8,1), (5,9,0),
   (5,9,1), (5,10,0), (5,10,1), (6,0,0), (6,1,1), (6,8,0), (6,9,0)]

private theorem sim3 : Checks step2 step3 5 5 triples3 := by
  unfold Checks
  decide +kernel

/-- Four unrestricted lifts. State 0 starts the run. State 6 is dead. -/
def step4 (q : Nat) (t : Tag) : Nat :=
  match q with
  | 0 => row t 0 1 1 2
  | 1 => row t 3 1 4 2
  | 2 => row t 5 6 7 2
  | 3 => row t 8 6 1 6
  | 4 => row t 3 9 4 10
  | 5 => row t 11 1 1 2
  | 6 => row t 6 6 6 6
  | 7 => row t 6 1 6 2
  | 8 => row t 12 6 7 2
  | 9 => row t 3 6 4 6
  | 10 => row t 1 6 6 2
  | 11 => row t 13 6 1 6
  | 12 => row t 14 1 1 2
  | 13 => row t 15 6 1 2
  | 14 => row t 16 6 1 6
  | 15 => row t 16 1 1 2
  | 16 => row t 0 6 1 2
  | _ => 6

private def triples4 : List Triple :=
  [(0,0,0), (0,0,1), (0,1,1), (0,16,0), (1,0,1), (1,1,1), (1,2,0),
   (1,5,1), (1,12,1), (1,15,1), (2,0,0), (2,1,1), (2,3,0), (2,4,1),
   (2,11,0), (2,14,0), (2,16,0), (3,5,0), (3,7,1), (4,0,0), (4,1,1),
   (4,8,0), (4,13,0), (4,16,0), (5,0,0), (5,0,1), (5,1,0), (5,1,1),
   (5,2,0), (5,3,0), (5,3,1), (5,4,1), (5,5,0), (5,5,1), (5,6,0),
   (5,6,1), (5,7,1), (5,8,0), (5,8,1), (5,9,1), (5,10,0), (5,11,0),
   (5,11,1), (5,12,0), (5,12,1), (5,13,0), (5,13,1), (5,14,0), (5,14,1),
   (5,15,0), (5,15,1), (5,16,0), (5,16,1), (6,1,1), (6,2,0), (6,9,1),
   (6,10,0), (7,1,1), (7,11,0), (8,0,0), (8,1,1), (8,7,1), (8,12,0),
   (8,15,0), (9,1,1), (9,13,0), (10,0,0), (10,1,1), (10,14,0), (10,15,0),
   (10,16,0)]

private theorem sim4 : Checks step3 step4 5 6 triples4 := by
  unfold Checks
  decide +kernel

def run4 (q : Nat) (w : List Tag) := w.foldl step4 q

theorem depth4_accepted {w : List Tag} (h : LiftDepth 4 w) : run4 0 w ≠ 6 := by
  obtain ⟨v, r, rfl, h⟩ := h
  obtain ⟨u, s, rfl, h⟩ := h
  obtain ⟨x, t, rfl, h⟩ := h
  obtain ⟨y, a, rfl, hy⟩ := h
  clear hy
  apply simulate sim4 _ r
  apply simulate sim3 _ s
  apply simulate sim2 _ t
  apply simulate sim1 _ a
  have zero : y.foldl step0 0 = 0 := by
    induction y with
    | nil => rfl
    | cons _ _ ih => exact ih
  rw [zero]
  decide

theorem step4_lt (q : Nat) (t : Tag) : step4 q t < 17 := by
  have small (u : Fin 17) (v : Tag) : step4 u.val v < 17 :=
    (by decide +kernel : ∀ i : Fin 17, ∀ j : Tag, step4 i.val j < 17) u v
  by_cases h : q < 17
  · exact small ⟨q, h⟩ t
  · obtain ⟨k, eq⟩ : ∃ k, q = k + 17 := ⟨q - 17, by omega⟩
    rw [eq]
    exact (by decide : 6 < 17)

theorem run4_lt (w : List Tag) : run4 0 w < 17 := by
  suffices aux : ∀ q, q < 17 → run4 q w < 17 from aux 0 (by decide)
  induction w with
  | nil => exact fun _ h => h
  | cons t _ ih => exact fun q _ => ih _ (step4_lt q t)

theorem run4_append (q : Nat) (u w : List Tag) :
    run4 q (u ++ w) = run4 (run4 q u) w := List.foldl_append

theorem step4_dead : ∀ t : Tag, step4 6 t = 6 := by decide +kernel

/-- Every path in the trimmed graph passes this filter, even if it does
not begin at the root. -/
theorem Recognizer.walk_depth4 {m : Nat} (D : Recognizer m) (c : Certificate D.accepts)
    {q s w} (h : D.Walk q w s) : run4 0 w ≠ 6 :=
  depth4_accepted (c.factor_depth ((D.factor_iff w).mpr ⟨q, s, h⟩) 4)

end SmallMachine1494Symbolic
