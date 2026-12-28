import SmallMachine1494SymbolicTwoLoops
import SmallMachine1494SymbolicShortRoute

/-!
# Bounded loops in the observed graph

Compare the two equal-length words up to their first difference, then
shorten each route back to that branching vertex. This is the graph
argument of Guillon and Richard (arXiv:1004.4743, Proposition 25, proof
of i ⇒ v) applied to the observed graph. The start of the fork is a
real cut on the ray. The two shortened walks need not be genuine.
-/

namespace SmallMachine1494Symbolic.RecordRay
open SmallMachine1494Lift TwoLoops

variable {D r : Nat} {p : RecordRay D r} {q s : Fin r} {u v w : List Tag}

private theorem Route.first {a : Tag} (h : p.Route q (a :: w) s) :
    ∃ j, p.color j = q ∧ p.tag j = a ∧ p.Route (p.color (j+1)) w s := by
  cases h with
  | cons j tail => exact ⟨j,rfl,rfl,tail⟩

/-- Both edges at the first disagreement are observed. They can each
be followed by a route back to the common source. -/
private theorem Route.fork (left : p.Route q u s) (right : p.Route q v s)
    (back : p.Route s w q) (len : u.length = v.length) (diff : u ≠ v) :
    ∃ i j a b, p.color j = p.color i ∧ p.tag i ≠ p.tag j ∧
      p.Route (p.color (i+1)) a (p.color i) ∧ p.Route (p.color (j+1)) b (p.color i) := by
  induction left generalizing v w with
  | nil =>
    exact (diff (List.length_eq_zero_iff.mp len.symm).symm).elim
  | @cons i t z tail ih =>
    cases v with
    | nil => simp at len
    | cons x xs =>
      obtain ⟨j,same,rfl,rest⟩ := right.first
      by_cases eq : p.tag i = p.tag j
      · have dest : p.color (j+1) = p.color (i+1) := by
          rw [p.next j, p.next i, same, eq]
        rw [dest] at rest
        have edge : p.Route (p.color i) [p.tag i] (p.color (i+1)) := .cons i (.nil _)
        exact ih rest (back.append edge) (Nat.succ.inj len) (fun e => diff (by rw [eq,e]))
      · exact ⟨i,j,_,_,same,eq,tail.append back,rest.append back⟩

theorem branching (p : RecordRay D r) :
    ∃ i j a b, p.color j = p.color i ∧ p.tag i ≠ p.tag j ∧
      p.Route (p.color (i+1)) a (p.color i) ∧ p.Route (p.color (j+1)) b (p.color i) := by
  obtain ⟨q,marks⟩ := p.returns
  obtain ⟨i,j,x,u,_,lt,first,second,_,a,later⟩ := marks 0
  obtain ⟨k,v,_,_,long,third,b⟩ := later 0
  have ne := (first.wrong_order second third lt long).2
  exact (a.append b).fork (b.append a) (.nil q) (by simp [Nat.add_comm]) ne

private theorem observed_prefix (p : RecordRay D r) (i : Nat) :
    ∃ x, Reads p.tag x ∧ x.length = i ∧ ∃ y, Path 0 x y := by
  obtain ⟨u,walk,_,read⟩ := p.records i
  obtain ⟨lo,_,_,real,_⟩ := walk.arrival
  let w : List Tag := 1 :: u
  have size : i ≤ w.length := Nat.le_succ_of_le lo
  obtain ⟨y,front,_⟩ := Path.append_iff.mp
    (show Path 0 (w.take i ++ w.drop i) _ from by rw [List.take_append_drop]; exact real)
  refine ⟨w.take i,?_,List.length_take_of_le size,y,front⟩
  intro n hn
  rw [List.getElem_take]
  exact read n _

/-- Both returns now have length at most the palette size. Only the
prefix to their common vertex is guaranteed to be an actual trajectory.
This is a different conclusion from Closed.two_loops. -/
theorem Closed.short_loops (h : p.Closed) :
    ∃ x a b u v, Reads p.tag x ∧ (∃ y, Path 0 x y) ∧ a ≠ b ∧
      u.length < r ∧ v.length < r ∧
      p.Route (p.color x.length) (a :: u) (p.color x.length) ∧
      p.Route (p.color x.length) (b :: v) (p.color x.length) ∧
      Tree x (a :: u) (b :: v) ∧
      Tree x ((a :: u) ++ (b :: v)) ((b :: v) ++ (a :: u)) := by
  obtain ⟨i,j,_,_,same,diff,left,right⟩ := p.branching
  obtain ⟨u,us,shortU⟩ := left.shorten
  obtain ⟨v,vs,shortV⟩ := right.shorten
  obtain ⟨x,read,len,real⟩ := observed_prefix p i
  have a : p.Route (p.color x.length) (p.tag i :: u) (p.color x.length) := by
    rw [len]
    exact .cons i us
  have b : p.Route (p.color x.length) (p.tag j :: v) (p.color x.length) := by
    rw [len]
    exact same ▸ (show p.Route (p.color j) (p.tag j :: v) (p.color j) from
      .cons j (same.symm ▸ vs))
  exact ⟨x,p.tag i,p.tag j,u,v,read,real,diff,shortU,shortV,a,b,
    h.tree read a b,h.tree read (a.append b) (b.append a)⟩

end SmallMachine1494Symbolic.RecordRay

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift TwoLoops

/-- Each pair may have its own failing finite word and its own depth.
Using the empty prefix tests a weaker requirement than the one with x. -/
def PairExclusion (r : Nat) : Prop :=
  ∀ (a b : Tag) (u v : List Tag), a ≠ b → u.length < r → v.length < r →
    ∃ bits d, ¬ LiftDepth d (encode ((a :: u) ++ (b :: v)) ((b :: v) ++ (a :: u)) bits)

/-- A finite menu of return pairs for any given total state budget. -/
theorem PairExclusion.lower {M m : Nat} (stop : PairExclusion (M-1)) (pos : 2 ≤ M)
    (A : Recognizer m) (c : Certificate A.accepts) : M < m := by
  apply Nat.lt_of_not_ge
  intro small
  obtain ⟨_,closed⟩ := A.closedRay c small pos
  obtain ⟨_,a,b,u,v,_,_,diff,lu,lv,_,_,_,tree⟩ := closed.short_loops
  obtain ⟨bits,d,bad⟩ := stop a b u v diff lu lv
  exact bad (tree.free bits d)

/-- Sufficient condition only. A positive unanchored example would
block this route without supplying a certificate. -/
theorem unbounded_of_pair_exclusions
    (stop : ∀ B : Nat, ∃ r ≥ B, PairExclusion r) :
    ∀ B : Nat, ∃ n : Nat, ∀ m ≤ B, ∀ A : Recognizer m, ¬ A.Tests n := by
  apply Recognizer.unbounded_iff.mpr
  intro m A c
  obtain ⟨r,big,bad⟩ := stop (m+1)
  have small := PairExclusion.lower (M := r+1) bad (by omega) A c
  omega

end SmallMachine1494Symbolic
