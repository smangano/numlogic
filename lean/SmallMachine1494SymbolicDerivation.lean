import SmallMachine1494SymbolicMerge

/-!
# Nested exclusions for deterministic cut colorings

A branch assuming two equal colors gets all equalities along a
verified common label sequence. If that branch is contradictory, the
other branch may use the original pair as a proved inequality. Facts
established under an assumption stay local to that branch.

Each group is a path of equalities, with repetitions allowed. Distinct
groups must conflict somewhere, but the witnesses may vary by pair.
-/

namespace SmallMachine1494Symbolic.Merge
open SmallMachine1494Lift

/-- A leaf supplies either a clique of groups or a single inconsistent
group. A branch first refutes a merge, then uses its exclusion. -/
inductive Proof where
  | finish (groups : List (List Nat))
  | forbid (i j n : Nat) (absurd next : Proof)

private abbrev Pairs := List (Nat × Nat)

private def has (pairs : Pairs) (i j : Nat) : Bool :=
  pairs.contains (i,j) || pairs.contains (j,i)

private def linked (eqs : Pairs) : Nat → List Nat → Bool
  | _, [] => true
  | i, j :: js => (i == j || has eqs i j) && linked eqs j js

private def path (eqs : Pairs) : List Nat → Bool
  | [] => false
  | i :: js => linked eqs i js

private def clash (direct : Nat → Nat → Bool) (ne : Pairs) (a b : List Nat) : Bool :=
  a.any fun i => b.any fun j => direct i j || has ne i j

private def clique (direct : Nat → Nat → Bool) (ne : Pairs) : List (List Nat) → Bool
  | [] => true
  | a :: gs => gs.all (clash direct ne a) && clique direct ne gs

private def close (direct : Nat → Nat → Bool) (r : Nat) (eqs ne : Pairs) (gs : List (List Nat)) : Bool :=
  gs.all (path eqs) && ((decide (r < gs.length) && clique direct ne gs) ||
    (gs.length == 1 && clash direct ne (gs.headD []) (gs.headD [])))

private def extend (i j n : Nat) (eqs : Pairs) : Pairs :=
  (List.range (n+1)).map (fun t => (i+t,j+t)) ++ eqs

private def verify (w : List Tag) (direct : Nat → Nat → Bool) (r : Nat) (eqs ne : Pairs) : Proof → Bool
  | .finish gs => close direct r eqs ne gs
  | .forbid i j n absurd next =>
    decide (i+n ≤ w.length) && decide (j+n ≤ w.length) &&
    (w.drop i).take n == (w.drop j).take n &&
    verify w direct r (extend i j n eqs) ne absurd && verify w direct r eqs ((i,j) :: ne) next

/-- Run the derivation with an arbitrary test for incompatible cuts.
Start with no equality assumptions or previously excluded pairs. -/
def edgeCheck (direct : Nat → Nat → Bool) (w : List Tag) (r : Nat) (p : Proof) : Bool :=
  verify w direct r [] [] p

/-- Instantiate the direct test with the repeated-label splice filter. -/
def check (step : Nat → Tag → Nat) (dead : Nat) (w : List Tag) (r : Nat) (p : Proof) : Bool :=
  edgeCheck (apart step dead w) w r p

variable {direct : Nat → Nat → Bool} {w : List Tag} {r : Nat} {c : Nat → Fin r} {eqs ne : Pairs}

private def Equal (c : Nat → Fin r) (eqs : Pairs) : Prop :=
  ∀ e ∈ eqs, c e.1 = c e.2

private def Unequal (c : Nat → Fin r) (ne : Pairs) : Prop :=
  ∀ e ∈ ne, c e.1 ≠ c e.2

private theorem linked_sound (equal : Equal c eqs) {i : Nat} {js : List Nat}
    (ok : linked eqs i js = true) : ∀ j ∈ js, c j = c i := by
  induction js generalizing i with
  | nil => simp
  | cons j js ih =>
    simp only [linked, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, has,
      List.contains_iff_mem] at ok
    have same : c j = c i := by
      rcases ok.1 with rfl | h | h
      · rfl
      · exact (equal _ h).symm
      · exact equal _ h
    intro k mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact same
    · exact (ih ok.2 _ h).trans same

private theorem path_sound (equal : Equal c eqs) {a : List Nat}
    (ok : path eqs a = true) : ∀ i ∈ a, c i = c (a.headD 0) := by
  cases a with
  | nil => contradiction
  | cons x xs =>
    intro i mem
    rcases List.mem_cons.mp mem with rfl | h
    · rfl
    · exact linked_sound equal (i := x) (js := xs) ok _ h

private theorem clique_pairs {gs : List (List Nat)} (ok : clique direct ne gs = true) :
    gs.Pairwise (fun a b => clash direct ne a b = true) := by
  induction gs with
  | nil => exact .nil
  | cons a gs ih =>
    rw [clique, Bool.and_eq_true, List.all_eq_true] at ok
    exact List.pairwise_cons.mpr ⟨ok.1, ih ok.2⟩

private theorem close_sound (edge : ∀ i j, direct i j = true → c i ≠ c j)
    (equal : Equal c eqs) (unequal : Unequal c ne) {gs : List (List Nat)}
    (ok : close direct r eqs ne gs = true) : False := by
  simp only [close, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq, beq_iff_eq] at ok
  have different (a b : List Nat) (ma : a ∈ gs) (mb : b ∈ gs)
      (bad : clash direct ne a b = true) : c (a.headD 0) ≠ c (b.headD 0) := by
    intro same
    simp only [clash, List.any_eq_true, Bool.or_eq_true, has, List.contains_iff_mem] at bad
    obtain ⟨i, mi, j, mj, reason⟩ := bad
    have eq := (path_sound equal (ok.1 _ ma) _ mi).trans
      (same.trans (path_sound equal (ok.1 _ mb) _ mj).symm)
    rcases reason with h | h | h
    · exact edge i j h eq
    · exact unequal _ h eq
    · exact unequal _ h eq.symm
  rcases ok.2 with ⟨big, full⟩ | ⟨one, bad⟩
  · let color (i : Nat) := c ((gs[i]?.getD []).headD 0)
    obtain ⟨i,j,lt,le,same⟩ := Recognizer.collision r (fun i => (color i).val)
      (fun i => (color i).isLt)
    have hi : i < gs.length := by omega
    have hj : j < gs.length := by omega
    have bad := List.pairwise_iff_getElem.mp (clique_pairs full) i j hi hj lt
    have eq : color i = color j := Fin.ext same
    simp only [color, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.getD_some] at eq
    exact different _ _ (List.getElem_mem hi) (List.getElem_mem hj) bad eq
  · have mem : gs.headD [] ∈ gs := by
      cases gs with
      | nil => contradiction
      | cons => exact List.mem_cons_self
    exact different _ _ mem mem bad rfl

private theorem extend_sound (rule : SuccessorRule w c) (equal : Equal c eqs)
    {i j n : Nat} (hi : i+n ≤ w.length) (hj : j+n ≤ w.length)
    (labels : (w.drop i).take n = (w.drop j).take n) (same : c i = c j) :
    Equal c (extend i j n eqs) := by
  intro e he
  rcases List.mem_append.mp he with new | old
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp new
    have bound : t ≤ n := Nat.le_of_lt_succ (List.mem_range.mp ht)
    have short := congrArg (List.take t) labels
    rw [List.take_take, List.take_take, Nat.min_eq_left bound] at short
    exact advance rule (by omega) (by omega) short same
  · exact equal e old

private theorem verify_sound (rule : SuccessorRule w c)
    (edge : ∀ i j, direct i j = true → c i ≠ c j)
    (equal : Equal c eqs) (unequal : Unequal c ne) {p : Proof}
    (ok : verify w direct r eqs ne p = true) : False := by
  induction p generalizing eqs ne with
  | finish gs => exact close_sound edge equal unequal ok
  | forbid i j n absurd next left right =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨hi, hj⟩, labels⟩, first⟩, second⟩ := ok
    have diff : c i ≠ c j := fun same =>
      left (extend_sound rule equal hi hj labels same) unequal first
    apply right equal _ second
    intro e he
    rcases List.mem_cons.mp he with rfl | old
    · exact diff
    · exact unequal _ old

theorem edgeCheck_sound {p : Proof} (rule : SuccessorRule w c)
    (edge : ∀ i j, direct i j = true → c i ≠ c j)
    (ok : edgeCheck direct w r p = true) : False :=
  verify_sound rule edge (eqs := []) (ne := []) (p := p) (by simp [Equal]) (by simp [Unequal]) ok

variable {step : Nat → Tag → Nat} {dead k : Nat}

theorem check_sound {w : List Tag} {r : Nat} {p : Proof}
    (filter : ∀ {v : List Tag}, LiftDepth k v → v.foldl step 0 ≠ dead)
    (ok : check step dead w r p = true) : ¬ DeterministicColors w k r := by
  rintro ⟨c, rule, splice⟩
  exact edgeCheck_sound (direct := apart step dead w) rule (fun _ _ => apart_sound filter rule splice) ok

/- For large proofs, check each listed direct conflict once. The
upper triangle is indexed by the two cut numbers, starting at zero.
Out-of-range and diagonal bits cannot supply an inequality. -/
private def bit (edges : List Nat) (i j : Nat) : Bool :=
  ((edges[i]?).getD 0).testBit j

private def validate (direct : Nat → Nat → Bool) (w : List Tag) (edges : List Nat) : Bool :=
  (List.range (w.length+1)).all fun j =>
    (List.range j).all fun i => !bit edges i j || direct i j

private def indexed (len : Nat) (edges : List Nat) (i j : Nat) : Bool :=
  if i < j then decide (j ≤ len) && bit edges i j
  else decide (j < i) && decide (i ≤ len) && bit edges j i

/-- Row i, bit j asserts a conflict between cuts i and j (i < j).
The list can omit unused conflicts. Every claimed conflict available
to the checker must first pass the direct test on this word. -/
def cachedEdgeCheck (direct : Nat → Nat → Bool) (w : List Tag) (r : Nat) (p : Proof) (edges : List Nat) : Bool :=
  validate direct w edges && edgeCheck (indexed w.length edges) w r p

theorem cachedEdgeCheck_sound {p : Proof} {edges : List Nat} (rule : SuccessorRule w c)
    (edge : ∀ i j, direct i j = true → c i ≠ c j)
    (ok : cachedEdgeCheck direct w r p edges = true) : False := by
  rw [cachedEdgeCheck, Bool.and_eq_true] at ok
  have checked := ok.1
  simp only [validate, List.all_eq_true, List.mem_range, Bool.or_eq_true] at checked
  have up (i j : Nat) (lt : i < j) (bound : j ≤ w.length) (h : bit edges i j = true) :
      c i ≠ c j := by
    apply edge
    exact (checked j (by omega) i lt).resolve_left (by simp [h])
  apply edgeCheck_sound rule _ ok.2
  intro i j test
  unfold indexed at test
  split at test
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at test
    exact up i j (by assumption) test.1 test.2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at test
    exact Ne.symm (up j i test.1.1 test.1.2 test.2)

/-- Cached version of the repeated-label splice test. -/
def cachedCheck (step : Nat → Tag → Nat) (dead : Nat) (w : List Tag) (r : Nat) (p : Proof) (edges : List Nat) : Bool :=
  cachedEdgeCheck (apart step dead w) w r p edges

theorem cachedCheck_sound {w : List Tag} {r : Nat} {p : Proof} {edges : List Nat}
    (filter : ∀ {v : List Tag}, LiftDepth k v → v.foldl step 0 ≠ dead)
    (ok : cachedCheck step dead w r p edges = true) : ¬ DeterministicColors w k r := by
  rintro ⟨c, rule, splice⟩
  exact cachedEdgeCheck_sound (direct := apart step dead w) rule (fun _ _ => apart_sound filter rule splice) ok

end SmallMachine1494Symbolic.Merge
