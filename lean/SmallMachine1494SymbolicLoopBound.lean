import SmallMachine1494SymbolicShortLoops
import SmallMachine1494SymbolicFilter16

/-!
# Two short returns cannot branch indefinitely

Check all four tags at every position using the verified depth-16
filter. At most four choices between uv and vu suffice for each
noncommuting pair with |u|, |v| ≤ 2. No initial context is needed.
-/

namespace SmallMachine1494Symbolic.TwoLoops
open SmallMachine1494Lift

/-- Include the current node and both subtrees. A depth bound on
binary choices is separate from the lift depth of the filter. -/
def survives (a b : List Tag) (q : Nat) : Nat → Bool
  | 0 => q != 18
  | n+1 => q != 18 && survives a b (a.foldl step16 q) n &&
      survives a b (b.foldl step16 q) n

private theorem survives_of_pass {a b : List Tag} {q : Nat} {n : Nat}
    (ok : ∀ bits : List Bool, bits.length ≤ n → (encode a b bits).foldl step16 q ≠ 18) :
    survives a b q n = true := by
  induction n generalizing q with
  | zero => exact bne_iff_ne.mpr (ok [] (Nat.le_refl _))
  | succ n ih =>
    rw [survives, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨bne_iff_ne.mpr (ok [] (Nat.zero_le _)),ih ?_⟩,ih ?_⟩
    · intro bits short
      simpa only [encode, Bool.false_eq_true, if_false, List.foldl_append]
        using ok (false :: bits) (Nat.succ_le_succ short)
    · intro bits short
      simpa only [encode, if_true, List.foldl_append]
        using ok (true :: bits) (Nat.succ_le_succ short)

def failsOrCommutes (u v : List Tag) : Bool :=
  u ++ v == v ++ u || !(survives (u ++ v) (v ++ u) 0 4)

set_option maxHeartbeats 8000000 in
private theorem one_one : ∀ a b : Tag, failsOrCommutes [a] [b] = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem one_two : ∀ a b c : Tag, failsOrCommutes [a] [b,c] = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem two_one : ∀ a b c : Tag, failsOrCommutes [a,b] [c] = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem two_two : ∀ a b c d : Tag, failsOrCommutes [a,b] [c,d] = true := by
  decide +kernel

private theorem short {u v : List Tag} (hu : u.length ≤ 2) (hv : v.length ≤ 2) :
    failsOrCommutes u v = true := by
  match u, v with
  | [], _ => simp [failsOrCommutes]
  | _, [] => simp [failsOrCommutes]
  | [a], [b] => exact one_one a b
  | [a], [b,c] => exact one_two a b c
  | [a,b], [c] => exact two_one a b c
  | [a,b], [c,d] => exact two_two a b c d
  | _ :: _ :: _ :: _, _ => simp at hu
  | _, _ :: _ :: _ :: _ => simp at hv

theorem short_obstruction {u v : List Tag} (hu : u.length ≤ 2) (hv : v.length ≤ 2)
    (ne : u ++ v ≠ v ++ u) :
    ∃ bits : List Bool, bits.length ≤ 4 ∧ ¬ LiftDepth 16 (encode (u ++ v) (v ++ u) bits) := by
  apply Classical.byContradiction
  intro none
  have pass : survives (u ++ v) (v ++ u) 0 4 = true := by
    apply survives_of_pass
    intro bits len
    apply depth16_accepted
    exact Classical.byContradiction (fun bad => none ⟨bits,len,bad⟩)
  have h := short hu hv
  simp [failsOrCommutes, ne, pass] at h

theorem no_short_returns {u v : List Tag} (x : List Tag)
    (hu : u.length ≤ 2) (hv : v.length ≤ 2) (ne : u ++ v ≠ v ++ u) :
    ¬ Tree x (u ++ v) (v ++ u) := by
  obtain ⟨bits,_,bad⟩ := short_obstruction hu hv ne
  exact fun tree => bad (tree.free bits 16)

end SmallMachine1494Symbolic.TwoLoops

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift TwoLoops

/-- A concrete instance of the finite-menu criterion. -/
theorem pair_exclusion_two : PairExclusion 2 := by
  intro a b u v diff lu lv
  have ne : (a :: u) ++ (b :: v) ≠ (b :: v) ++ (a :: u) := by
    simp [diff]
  obtain ⟨bits,_,bad⟩ := short_obstruction (u := a :: u) (v := b :: v) lu lv ne
  exact ⟨bits,16,bad⟩

/-- This holds at *every* vertex of the full reachable live graph,
including vertices never used on the distinguished record ray. -/
theorem Recognizer.short_returns_commute {m : Nat} (A : Recognizer m)
    (c : Certificate A.accepts) {q : A.Vertex} {u v : List Tag}
    (a : A.Walk q u q) (b : A.Walk q v q)
    (hu : u.length ≤ 2) (hv : v.length ≤ 2) : u ++ v = v ++ u := by
  apply Classical.byContradiction
  intro diff
  apply no_short_returns [] hu hv diff
  have loopU := (A.walk_iff q q u).mp a
  have loopV := (A.walk_iff q q v).mp b
  intro bits d
  have back : A.run q.val (encode (u ++ v) (v ++ u) bits) = q.val := by
    induction bits with
    | nil => rfl
    | cons bit bits ih =>
      cases bit <;> simp only [encode, Bool.false_eq_true, if_true, if_false, run_append,
        loopU, loopV, ih]
  exact c.factor_depth ((A.factor_iff _).mpr ⟨q,q,(A.walk_iff _ _ _).mpr back⟩) d

/-- The same local restriction applies at every color of a closed ray. -/
theorem RecordRay.Closed.short_returns_commute {D r : Nat} {p : RecordRay D r}
    (h : p.Closed) {q : Fin r} {u v : List Tag}
    (a : p.Route q u q) (b : p.Route q v q)
    (hu : u.length ≤ 2) (hv : v.length ≤ 2) : u ++ v = v ++ u :=
  Classical.byContradiction fun diff =>
    no_short_returns [] hu hv diff fun bits d =>
      h ((a.append b).mix (b.append a) bits) d

end SmallMachine1494Symbolic
