import SmallMachine1494SymbolicDepth

/-!
# Four incompatible cuts in the live graph

Use Birget's fooling-set criterion as stated in Jirásková, Lemma 1.2
(https://www.numdam.org/item/10.1051/ita:2006032.pdf#page=4).
The language here is the set of factors of accepted words. If two cuts
visit the same live state, crossing their left and right parts produces
another factor. For each pair of cuts one of the crossed words fails
the verified four-level filter. The dead residual costs one more state.
-/

namespace SmallMachine1494Symbolic.Recognizer
open SmallMachine1494Lift

variable {m : Nat} (D : Recognizer m)

/-- A path for a factor can use arbitrary context on each side. Keep
the live state between u and v and witnesses of these two contexts. -/
private def Cut (u v : List Tag) (q : D.Vertex) : Prop :=
  ∃ s t, D.run D.start (s ++ u) = q.val ∧ D.final (D.run q.val (v ++ t))

private theorem cut_exists (u v : List Tag) (h : Factors D.accepts (u ++ v)) :
    ∃ q, D.Cut u v q := by
  obtain ⟨s, t, h⟩ := h
  have ok : D.live (D.run D.start (s ++ u)) := by
    apply (D.prefix_iff _).mp
    exact ⟨v ++ t, by simpa only [List.append_assoc] using h⟩
  refine ⟨⟨_, ⟨s ++ u, rfl⟩, ok⟩, s, t, rfl, ?_⟩
  change D.final (D.run (D.run D.start (s ++ u)) (v ++ t))
  rw [← run_append]
  simpa only [accepts, List.append_assoc] using h

private theorem incompatible (c : Certificate D.accepts)
    {u v x y : List Tag} {a b : D.Vertex} (ha : D.Cut u v a) (hb : D.Cut x y b)
    (bad : run4 0 (u ++ y) = 6) : a ≠ b := by
  rintro rfl
  obtain ⟨s, _, left, _⟩ := ha
  obtain ⟨_, t, _, right⟩ := hb
  have splice : Factors D.accepts (u ++ y) := by
    refine ⟨s, t, ?_⟩
    rw [accepts, ← List.append_assoc s u y, List.append_assoc, run_append, left]
    exact right
  exact depth4_accepted (c.factor_depth splice 4) bad

/-- The four splits are 233232|102, 23323|2102, 210|20230 and 123|323.
The first two cuts use the same factor. This is a conditional bound. -/
theorem four_cuts (c : Certificate D.accepts)
    (h₁ : Factors D.accepts [2,3,3,2,3,2,1,0,2])
    (h₂ : Factors D.accepts [2,1,0,2,0,2,3,0])
    (h₃ : Factors D.accepts [1,2,3,3,2,3]) : 5 ≤ m := by
  obtain ⟨a, ha⟩ := D.cut_exists [2,3,3,2,3,2] [1,0,2] h₁
  obtain ⟨b, hb⟩ := D.cut_exists [2,3,3,2,3] [2,1,0,2] h₁
  obtain ⟨d, hd⟩ := D.cut_exists [2,1,0] [2,0,2,3,0] h₂
  obtain ⟨e, he⟩ := D.cut_exists [1,2,3] [3,2,3] h₃
  obtain ⟨f, inj⟩ := D.live_budget c
  have ab : f a ≠ f b := fun eq => D.incompatible c ha hb (by decide +kernel) (inj eq)
  have ad : f a ≠ f d := fun eq => D.incompatible c ha hd (by decide +kernel) (inj eq)
  have bd : f b ≠ f d := fun eq => D.incompatible c hb hd (by decide +kernel) (inj eq)
  have ea : f e ≠ f a := fun eq => D.incompatible c he ha (by decide +kernel) (inj eq)
  have eb : f e ≠ f b := fun eq => D.incompatible c he hb (by decide +kernel) (inj eq)
  have de : f d ≠ f e := fun eq => D.incompatible c hd he (by decide +kernel) (inj eq)
  omega

end SmallMachine1494Symbolic.Recognizer
