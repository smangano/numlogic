import SmallMachine1494SymbolicExact
import SmallMachine1494SymbolicCuts

/-!
# The finite-depth question for symbolic readers

A chain of k lifts in one language is weaker than closure of that language.
Only the last word needs to pass the exact-validator test for the linear
bound. The factor argument needs no exactness but does need the cuts.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

/-- Every word along this particular chain, including the base, is accepted. -/
inductive Stage (L : List Tag → Prop) : Nat → List Tag → Prop
  | base : L [1] → Stage L 0 [1]
  | lift {k w v d r} : Stage L k w → L v → initial v r = 0 →
      project v r = List.replicate d 0 ++ w → Stage L (k+1) v

variable {L : List Tag → Prop} {w : List Tag} {k : Nat}

theorem Stage.endpoint (s : Stage L k w) : L w ∧ ∃ z, Path 0 w z ∧ 2^k ≤ z := by
  induction s with
  | base acc =>
    refine ⟨acc, 1, ?_, by decide⟩
    rw [Path, Path]
    exact ⟨rfl, by decide +kernel⟩
  | @lift k w v d r _ acc init eq ih =>
    obtain ⟨_, z, p, big⟩ := ih
    have parent := p.wait d
    rw [← eq] at parent
    have child := lift_path parent
    rw [init] at child
    exact ⟨acc, 2*z+r.val, child, by rw [Nat.pow_succ]; omega⟩

theorem Certificate.stages (c : Certificate L) (k : Nat) : ∃ w, Stage L k w := by
  induction k with
  | zero => exact ⟨[1], .base c.base⟩
  | succ _ ih =>
    obtain ⟨w, stage⟩ := ih
    obtain ⟨v, _, _, hv, init, eq⟩ := c.closed w stage.endpoint.1
    exact ⟨v, .lift stage hv init eq⟩

namespace Recognizer
variable {m : Nat} {A : Recognizer m}

/-- A separate reader may be used for each k. It need only contain
one chain, but it may never accept a fictitious path from zero. -/
theorem GenuineOnly.stage_bound (sound : A.GenuineOnly) (s : Stage A.accepts k w) :
    k + 3 ≤ m := by
  obtain ⟨acc, _, path, high⟩ := s.endpoint
  exact sound.states acc path high

theorem unbounded_genuine (M : Nat) :
    ∃ k, ∀ m ≤ M, ∀ A : Recognizer m, A.GenuineOnly → ¬ ∃ w, Stage A.accepts k w := by
  refine ⟨M, ?_⟩
  rintro m le A sound ⟨_, stage⟩
  have := sound.stage_bound stage
  omega

/-- The finite-depth symbolic test allows fictitious words and checks
all factors with free boundaries. It does not require all accepted words
to have accepted children. -/
def Passes (A : Recognizer m) (depth : Nat) : Prop :=
  (∃ w, Stage A.accepts depth w) ∧ ∀ u, Factors A.accepts u → LiftDepth depth u

theorem passes_of_certificate (c : Certificate A.accepts) (depth : Nat) : A.Passes depth :=
  ⟨c.stages depth, fun _ h => c.factor_depth h depth⟩

theorem Passes.cuts {n : Nat} (p : A.Passes k) (pos : 1 ≤ k)
    (h : LiftCutsAt (fun d => d ≤ k) A.accepts n) : n+1 ≤ m :=
  A.finite_cut_bound pos p.2 h

end Recognizer
end SmallMachine1494Symbolic
