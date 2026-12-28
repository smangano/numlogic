import SmallMachine1494SymbolicRay

/-!
# Every path in the observed color graph lifts

Claude's graph condition (board, 28 December 2026, 00:29 UTC) keeps
only transitions actually used on the ray. Arbitrary concatenations
at matching colors are walks in the full reader's live graph, hence
factors of accepted words. A preimage of such a walk is allowed to
leave the observed graph.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

variable {D r m : Nat} {u v w : List Tag}

namespace RecordRay

/-- A route can follow any observed edge out of the current color. -/
inductive Route (p : RecordRay D r) : Fin r → List Tag → Fin r → Prop where
  | nil (q : Fin r) : Route p q [] q
  | cons (i : Nat) {w : List Tag} {q : Fin r} :
      Route p (p.color (i+1)) w q → Route p (p.color i) (p.tag i :: w) q

/-- All routes, including routes that use many splices, must lift. -/
def Closed (p : RecordRay D r) : Prop :=
  ∀ {q s w}, p.Route q w s → ∀ d, LiftDepth d w

variable {p : RecordRay D r} {q s t : Fin r}

theorem Route.append (a : p.Route q u s) (b : p.Route s v t) :
    p.Route q (u ++ v) t := by
  induction a with
  | nil => exact b
  | cons i _ ih => exact .cons i (ih b)

theorem Route.segment (h : Reads p.tag (u ++ v)) :
    p.Route (p.color u.length) v (p.color (u ++ v).length) := by
  induction v generalizing u with
  | nil => simpa using Route.nil (p := p) (p.color u.length)
  | cons x v ih =>
    have head : x = p.tag u.length := by
      have eq := h u.length (by simp)
      simpa only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero] using eq
    have rest := ih (u := u ++ [x]) (by simpa using h)
    rw [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at rest
    subst x
    exact .cons u.length rest

end RecordRay

namespace Recognizer

variable {A : Recognizer m}

/-- One actual vertex at every cut, with equality precisely tracked by
the colors. The first vertex may be reached after a nonempty context. -/
structure Realizes (A : Recognizer m) (p : RecordRay D r) where
  vertex : Nat → A.Vertex
  follows : ∀ i, A.step (vertex i).val (p.tag i) = (vertex (i+1)).val
  identifies : ∀ i j, p.color i = p.color j ↔ vertex i = vertex j

/-- Even concatenations never seen on the original ray are readable
from the corresponding live vertex. -/
theorem Realizes.route {p : RecordRay D r} (R : A.Realizes p) {q s : Fin r}
    (path : p.Route q w s) {i : Nat} (starts : p.color i = q) :
    ∃ j, p.color j = s ∧ A.Walk (R.vertex i) w (R.vertex j) := by
  induction path generalizing i with
  | nil => exact ⟨i,starts,.nil _⟩
  | cons k _ ih =>
    obtain ⟨j,last,tail⟩ := ih (i := k+1) rfl
    rw [(R.identifies i k).mp starts]
    exact ⟨j,last,.cons (R.follows k) tail⟩

theorem Realizes.closed {p : RecordRay D r} (R : A.Realizes p)
    (c : Certificate A.accepts) : p.Closed := by
  intro q s w path
  apply c.factor_depth
  apply (A.factor_iff _).mpr
  cases path with
  | nil => exact ⟨_,_,.nil (R.vertex 0)⟩
  | cons k tail =>
    obtain ⟨_,_,rest⟩ := R.route tail (i := k+1) rfl
    exact ⟨_,_,.cons (R.follows k) rest⟩

private theorem keep_positive {x : Nat} (h : StaysPositive x (u ++ v)) :
    StaysPositive x u := by
  induction u generalizing x with
  | nil => trivial
  | cons t u ih => exact ⟨h.1,ih h.2⟩

/-- Start each finite witness at the last departure from zero. Keep
the surrounding accepted word so the actual state at every cut survives. -/
private theorem positive_factor (A : Recognizer m) (c : Certificate A.accepts)
    {M : Nat} (small : m ≤ M) (pos : 2 ≤ M) (k : Nat) :
    ∃ u, SmallMachine1494Symbolic.Walk (3*M/2-2) (2^k) 1 2 (3*M/2-2) u ∧
      StaysPositive 1 u ∧ Factors A.accepts (1 :: u) := by
  obtain ⟨b, w, _, mem, chain⟩ := A.chains c (A.spacing c small pos) k
  rw [Nat.sub_sub] at chain
  obtain ⟨u,rfl,walk⟩ := chain.walk
  obtain ⟨v,⟨left,right,eq⟩,ok,h⟩ := restart walk
  refine ⟨v,ok,h,List.replicate b 0 ++ left,right,?_⟩
  rw [← eq] at mem
  simpa only [List.append_assoc] using mem

/-- Finite cuts, including the right endpoint, are reachable and live. -/
private theorem vertices (h : Factors A.accepts w) :
    ∃ q : Nat → A.Vertex,
      ∀ i (hi : i < w.length), A.step (q i).val w[i] = (q (i+1)).val := by
  obtain ⟨p,s,acc⟩ := h
  let q (i : Nat) := A.run A.start (p ++ w.take i)
  have live (i : Nat) : A.live (q i) := by
    refine ⟨w.drop i ++ s,?_⟩
    unfold q
    rw [← run_append, List.append_assoc, ← List.append_assoc (w.take i),
      List.take_append_drop]
    simpa only [accepts, List.append_assoc] using acc
  refine ⟨fun i => ⟨q i,⟨_,rfl⟩,live i⟩,?_⟩
  intro i hi
  change A.step (q i) w[i] = q (i+1)
  unfold q
  rw [List.take_succ_eq_append_getElem hi, ← List.append_assoc, A.run_append _ (p ++ w.take i)]
  rfl

/-- Diagonalize actual reader states together with labels. We cannot
recover them from arbitrary previously chosen single-splice colors. -/
private theorem trace (A : Recognizer m)
    (good : ∀ k : Nat, ∃ u, SmallMachine1494Symbolic.Walk D (2^k) 1 2 D u ∧
      StaysPositive 1 u ∧ Factors A.accepts (1 :: u)) :
    ∃ (a : Nat → Tag) (q : Nat → A.Vertex),
      (∀ i, A.step (q i).val (a i) = (q (i+1)).val) ∧
      ∀ k : Nat, ∃ u, SmallMachine1494Symbolic.Walk D (2^k) 1 2 D u ∧
        StaysPositive 1 u ∧ Reads a (1 :: u) := by
  obtain ⟨u,h⟩ := Classical.axiomOfChoice good
  let w (k) := 1 :: u k
  obtain ⟨v,steps⟩ := Classical.axiomOfChoice (fun k => vertices (h k).2.2)
  obtain ⟨a,t,limit⟩ := finite_diagonal (fun k i => (w k)[i]?.getD 0)
    (fun k i => (v k i).val)
  have agree (L N : Nat) : ∃ k ≥ N, L ≤ (w k).length ∧
      (∀ i (hi : i < (w k).length), i < L → (w k)[i] = a i) ∧
      (∀ i ≤ L, (v k i).val = t i) := by
    obtain ⟨k,large,eq⟩ := limit (L+1) (max L N)
    have size : k ≤ (w k).length := Nat.le_succ_of_le (h k).1.arrival.1
    refine ⟨k,by omega,by omega,?_,fun i hi => (eq i (by omega)).2⟩
    intro i hi lt
    have e := (eq i (by omega)).1
    rwa [List.getElem?_eq_getElem hi, Option.getD_some] at e
  have live (i : Nat) : A.reachable (t i) ∧ A.live (t i) := by
    obtain ⟨k,_,_,_,col⟩ := agree i 0
    rw [← col i (Nat.le_refl _)]
    exact (v k i).property
  refine ⟨a,fun i => ⟨t i,live i⟩,?_,?_⟩
  · intro i
    obtain ⟨k,_,len,lab,col⟩ := agree (i+1) 0
    have lt : i < (w k).length := len
    change A.step (t i) (a i) = t (i+1)
    rw [← col i (by omega), ← col (i+1) (by omega), ← lab i lt (by omega)]
    exact steps k i lt
  · intro j
    obtain ⟨k,le,_,lab,_⟩ := agree (j*D+1) j
    obtain ⟨x,y,split,walk⟩ := (h k).1.truncate (Nat.le_refl D)
      (Nat.pow_le_pow_right (by decide) le) (Nat.le_refl D)
    have pos := (h k).2.1
    rw [split] at pos
    refine ⟨x,walk,keep_positive pos,?_⟩
    rw [show w k = (1 :: x) ++ y by simp [w,split]] at lab
    intro i hi
    have bd := walk.arrival.2.1
    have e := lab i (by rw [List.length_append]; omega)
      (by rw [List.length_cons] at hi; omega)
    rwa [List.getElem_append_left hi] at e

private theorem run_to_cut {a : Nat → Tag} {q : Nat → A.Vertex}
    (follows : ∀ i, A.step (q i).val (a i) = (q (i+1)).val)
    (read : Reads a w) (i : Nat) (hi : i ≤ w.length) :
    A.run (q 0).val (w.take i) = (q i).val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.take_succ_eq_append_getElem hi, run_append, ih (by omega), read i hi]
    exact follows i

/-- Keep the original live vertices even though colors have been packed
into M-1 slots. The total table's behavior on unused edges is irrelevant. -/
theorem realizedRay (A : Recognizer m) (c : Certificate A.accepts)
    {M : Nat} (small : m ≤ M) (pos : 2 ≤ M) :
    ∃ p : RecordRay (3*M/2-2) (M-1), Nonempty (A.Realizes p) := by
  classical
  obtain ⟨a,q,follows,records⟩ := A.trace (A.positive_factor c small pos)
  obtain ⟨number,inj⟩ := A.live_budget c
  let color (i : Nat) : Fin (M-1) := Fin.castLE (by omega) (number (q i))
  have same (i j) : color i = color j ↔ q i = q j := by
    constructor
    · intro eq
      exact inj (Fin.ext (congrArg (@Fin.val (M-1)) eq))
    · intro eq
      simp only [color,eq]
  let seen (s : Fin (M-1)) (t : Tag) (i : Nat) := color i = s ∧ a i = t
  let δ (s : Fin (M-1)) (t : Tag) :=
    if h : ∃ i, seen s t i then color (h.choose+1) else s
  have next (i : Nat) : color (i+1) = δ (color i) (a i) := by
    have e : ∃ j, seen (color i) (a i) j := ⟨i,rfl,rfl⟩
    rw [show δ (color i) (a i) = color (e.choose+1) by exact dif_pos e]
    apply (same _ _).mpr
    apply Subtype.ext
    rw [← follows, ← follows, (same _ _).mp e.choose_spec.1, e.choose_spec.2]
  refine ⟨⟨a,color,δ,next,records,?_⟩,⟨⟨q,follows,same⟩⟩⟩
  intro w read i j hi hj eq
  apply c.factor_depth
  apply (A.factor_iff _).mpr
  refine ⟨q 0,q w.length,(A.walk_iff _ _ _).mpr ?_⟩
  rw [run_append, run_to_cut follows read i hi, (same i j).mp eq,
      ← run_to_cut follows read j hj, ← run_append, List.take_append_drop]
  simpa using run_to_cut follows read w.length (Nat.le_refl _)

/-- Every full symbolic certificate forces a closed ray at its spacing
deadline and with at most M-1 observed live colors. -/
theorem closedRay (A : Recognizer m) (c : Certificate A.accepts)
    {M : Nat} (small : m ≤ M) (pos : 2 ≤ M) :
    ∃ p : RecordRay (3*M/2-2) (M-1), p.Closed := by
  obtain ⟨p,⟨R⟩⟩ := A.realizedRay c small pos
  exact ⟨p,R.closed c⟩

end Recognizer
end SmallMachine1494Symbolic
