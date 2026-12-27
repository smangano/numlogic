import SmallMachine1494SymbolicPrefix

/-!
# Birget's bound for a family of cuts

Birget's fooling set lemma, as proved in Jirásková, Definition 1.1 and
Lemma 1.2, p. 488 (https://www.numdam.org/item/10.1051/ita:2006032.pdf#page=4),
applies to the language of factors. It is enough for one of the two
crossed words to be forbidden. A complete deterministic recognizer of
the original language also needs a dead state.

This file makes the counting step of the four-cut argument independent
of the size of the family. Producing such families remains a separate task.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

/-- Each pair of cuts has a failed crossing at some depth allowed
by the predicate K. Each unmodified word must occur as a factor. -/
def LiftCutsAt (K : Nat → Prop) (L : List Tag → Prop) (n : Nat) : Prop :=
  ∃ u v : Fin n → List Tag, (∀ i, Factors L (u i ++ v i)) ∧
    ∀ i j, i ≠ j → ∃ k, K k ∧ (¬ LiftDepth k (u i ++ v j) ∨ ¬ LiftDepth k (u j ++ v i))

/-- In the full certificate problem, allow arbitrary finite depths. -/
abbrev LiftCuts := LiftCutsAt (fun _ => True)

theorem LiftDepth.of_le {k d : Nat} {w : List Tag} (h : LiftDepth d w)
    (le : k ≤ d) : LiftDepth k w := by
  induction k generalizing d w with
  | zero => trivial
  | succ k ih =>
    cases d with
    | zero => exact False.elim (Nat.not_succ_le_zero k le)
    | succ d =>
      obtain ⟨v, r, proj, next⟩ := h
      exact ⟨v, r, proj, ih next (Nat.le_of_succ_le_succ le)⟩

namespace Recognizer

-- Count disjoint nonempty sets of possible states without making any
-- infinite choice. Remove a witness for the first set and close the gap.
private theorem count_states {n m : Nat} (R : Fin n → Fin m → Prop)
    (exists_state : ∀ i, ∃ q, R i q)
    (separate : ∀ i j q, R i q → R j q → i = j) : n ≤ m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨a, ha⟩ := exists_state 0
    let compress (q : Fin m) := if q.val < a.val then q.val else q.val - 1
    let S (i : Fin n) (r : Fin (m-1)) :=
      ∃ q, R i.succ q ∧ r.val = compress q
    have avoid (i : Fin n) (q) (h : R i.succ q) : q ≠ a := by
      rintro rfl
      exact Fin.succ_ne_zero i (separate _ _ _ h ha)
    have nonempty (i) : ∃ r, S i r := by
      obtain ⟨q, h⟩ := exists_state i.succ
      have := avoid i q h
      exact ⟨⟨compress q, by unfold compress; split <;> omega⟩, q, h, rfl⟩
    have disjoint (i j r) (hi : S i r) (hj : S j r) : i = j := by
      obtain ⟨p, hp, ep⟩ := hi
      obtain ⟨q, hq, eq⟩ := hj
      have := avoid i p hp
      have := avoid j q hq
      have same : p = q := by
        unfold compress at ep eq
        split at ep <;> split at eq <;> omega
      subst q
      exact Fin.succ_inj.mp (separate _ _ _ hp hq)
    have bound := ih S nonempty disjoint
    have := a.isLt
    omega

variable {m n : Nat} (D : Recognizer m)

/-- A forbidden factor costs at least one dead state. Distinct cuts
must use distinct live states, even in different accepting contexts. -/
theorem birget_bound {dead : List Tag} (forbidden : ¬ Factors D.accepts dead)
    {u v : Fin n → List Tag} (occur : ∀ i, Factors D.accepts (u i ++ v i))
    (cross : ∀ i j, i ≠ j →
      ¬ Factors D.accepts (u i ++ v j) ∨ ¬ Factors D.accepts (u j ++ v i)) :
    n + 1 ≤ m := by
  let R (i : Fin n) (q : Fin m) :=
    ∃ s t, D.run D.start (s ++ u i) = q ∧ D.final (D.run q (v i ++ t))
  have splice {i j q} (hi : R i q) (hj : R j q) :
      Factors D.accepts (u i ++ v j) := by
    obtain ⟨s, _, left, _⟩ := hi
    obtain ⟨_, t, _, right⟩ := hj
    refine ⟨s, t, ?_⟩
    rw [accepts, ← List.append_assoc s (u i) (v j), List.append_assoc, run_append, left]
    exact right
  have live {i q} (hi : R i q) : D.live q := by
    obtain ⟨_, t, _, h⟩ := hi
    exact ⟨_, h⟩
  let S : Fin (n+1) → Fin m → Prop := Fin.cases (fun q => ¬ D.live q) R
  apply count_states S
  · intro i
    cases i using Fin.cases with
    | zero =>
      refine ⟨D.run D.start dead, ?_⟩
      simp only [S, Fin.cases_zero]
      rintro ⟨t, h⟩
      exact forbidden ⟨[], t, by simpa only [List.nil_append, accepts, run_append]⟩
    | succ i =>
      obtain ⟨s, t, h⟩ := occur i
      refine ⟨D.run D.start (s ++ u i), ?_⟩
      simp only [S, Fin.cases_succ]
      refine ⟨s, t, rfl, ?_⟩
      rw [← run_append]
      simpa only [accepts, List.append_assoc] using h
  · intro i j q
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [S, Fin.cases_zero, Fin.cases_succ] <;> intro hi hj
    · trivial
    · exact False.elim (hi (live hj))
    · exact False.elim (hj (live hi))
    · rename_i i j
      by_cases e : i = j
      · rw [e]
      rcases cross i j e with bad | bad
      · exact False.elim (bad (splice hi hj))
      · exact False.elim (bad (splice hj hi))

/-- Only the factor test is needed for the lower bound. Depth one
is required to exclude 31 and pay for the dead state. -/
theorem cut_bound_at {K : Nat → Prop} (one : K 1)
    (coverage : ∀ w, Factors D.accepts w → ∀ k, K k → LiftDepth k w)
    (h : LiftCutsAt K D.accepts n) : n + 1 ≤ m := by
  obtain ⟨u, v, occur, cross⟩ := h
  have dead : ¬ Factors D.accepts [3,1] := by
    intro h
    obtain ⟨v, r, eq, _⟩ := coverage _ h 1 one
    have ok := (project_avoids v r).1
    rw [eq] at ok
    exact Bool.noConfusion ok.2
  apply D.birget_bound dead occur
  intro i j ne
  obtain ⟨k, hk, bad | bad⟩ := cross i j ne
  · exact Or.inl fun hw => bad (coverage _ hw k hk)
  · exact Or.inr fun hw => bad (coverage _ hw k hk)

/-- A reader for a finite-depth test need not be a certificate. -/
theorem finite_cut_bound {d : Nat} (positive : 1 ≤ d)
    (coverage : ∀ w, Factors D.accepts w → LiftDepth d w)
    (h : LiftCutsAt (fun k => k ≤ d) D.accepts n) : n + 1 ≤ m :=
  D.cut_bound_at positive (fun w hw _ le => (coverage w hw).of_le le) h

/-- The crossed words may be ruled out at different lift depths. -/
theorem cut_bound (c : Certificate D.accepts) (h : LiftCuts D.accepts n) :
    n + 1 ≤ m :=
  D.cut_bound_at trivial (fun _ hw k _ => c.factor_depth hw k) h

/-- Conditional obstruction. The hypotheses supply the cuts, which
cannot be inferred from the sizes of the unrestricted image automata. -/
theorem no_certificate_of_unbounded_cuts (h : ∀ n, LiftCuts D.accepts n) :
    ¬ Certificate D.accepts := by
  intro c
  exact Nat.not_succ_le_self m (D.cut_bound c (h m))

end Recognizer
end SmallMachine1494Symbolic
