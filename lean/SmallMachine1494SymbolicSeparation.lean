import SmallMachine1494SymbolicRestart
import SmallMachine1494SymbolicLimit

/-!
# Quantifiers for the deterministic record test

A failure at one height persists at all greater heights, as long as
the deadline and the palette are not relaxed. No uniform growth rate
is needed for the implication to unbounded proof memory. What matters
is excluding every fixed palette at some depth for its own deadline.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

theorem DeterministicColors.widen {w : List Tag} {k r s : Nat}
    (h : DeterministicColors w k r) (le : r ≤ s) : DeterministicColors w k s := by
  obtain ⟨c,rule,splice⟩ := h
  have inj {i j : Nat} (eq : Fin.castLE le (c i) = Fin.castLE le (c j)) :
      c i = c j := Fin.ext (congrArg (@Fin.val s) eq)
  refine ⟨fun i => Fin.castLE le (c i), ?_, ?_⟩
  · intro i j hi hj same label
    exact congrArg (Fin.castLE le) (rule i j hi hj (inj same) label)
  · intro i j hi hj same
    exact splice i j hi hj (inj same)

/-- Stop the later walk at the earlier threshold. Extra time for
each record is harmless, including on a tick meeting the deadline. -/
theorem Walk.truncate {d D g G x h f F : Nat} {u : List Tag}
    (w : Walk d G x h f u) (gap : d ≤ D) (goal : g ≤ G) (fuel : f ≤ F) :
    ∃ v t, u = v ++ t ∧ Walk D g x h F v := by
  induction u generalizing x h f F with
  | nil =>
    exact ⟨[],[],rfl,Nat.lt_of_le_of_lt goal w⟩
  | cons a u ih =>
    by_cases need : h ≤ g
    · rw [Walk] at w
      obtain ⟨v,t,rfl,ok⟩ := ih w.2.2.2
        (F := if h ≤ SmallMachine1494Free.g (state (choice a)) x
              then D else F-1) (by split <;> omega)
      exact ⟨a :: v,t,rfl,w.1,need,Nat.lt_of_lt_of_le w.2.2.1 fuel,ok⟩
    · exact ⟨[],a :: u,rfl,Nat.lt_of_not_ge need⟩

/-- Each word gets its own transition table. The path is normalized
to start immediately after the first departure from zero. -/
def Separated (D k r : Nat) : Prop :=
  ∀ {u : List Tag}, Walk D (2^k) 1 2 D u → ¬ DeterministicColors (1 :: u) k r

/-- The restart lemma allows a search to discard every return to zero. -/
theorem Separated.of_positive {D k r : Nat}
    (stop : ∀ {v : List Tag}, Walk D (2^k) 1 2 D v → StaysPositive 1 v →
      ¬ DeterministicColors (1 :: v) k r) : Separated D k r := by
  intro u walk det
  obtain ⟨v,sub,w,pos⟩ := restart walk
  exact stop w pos (det.segment sub (Nat.le_refl k))

theorem Separated.mono {D k r d l s : Nat}
    (sep : Separated D k r) (gap : d ≤ D) (depth : k ≤ l) (budget : s ≤ r) :
    Separated d l s := by
  intro u walk paint
  obtain ⟨v,t,rfl,w⟩ := walk.truncate gap (Nat.pow_le_pow_right (by decide : 0 < 2) depth) gap
  have sub : (1 :: v) <:+: 1 :: (v ++ t) := ⟨[],t,rfl⟩
  exact sep w ((paint.segment sub depth).widen budget)

/-- A test at the spacing deadline rules out every smaller reader too. -/
theorem Separated.lower {M k : Nat} (sep : Separated (3*M/2-2) k (M-1))
    (pos : 2 ≤ M) {m : Nat} (A : Recognizer m) (c : Certificate A.accepts) : M < m := by
  apply Nat.lt_of_not_ge
  intro small
  obtain ⟨_,w,_,_,det⟩ := A.spaced_deterministic c small pos k
  exact sep w det

/-- Sufficient condition. The hypothesis is open. A cofinal sequence
of excluded budgets suffices, and its test depths may vary freely. -/
theorem unbounded_of_separations
    (many : ∀ B : Nat, ∃ M k : Nat, B ≤ M ∧ Separated (3*M/2-2) k (M-1)) :
    ∀ B : Nat, ∃ n : Nat, ∀ m ≤ B, ∀ A : Recognizer m, ¬ A.Tests n := by
  apply Recognizer.unbounded_iff.mpr
  intro m A c
  obtain ⟨M,_,le,sep⟩ := many (m+2)
  exact Nat.not_lt_of_ge (by omega : m ≤ M) (sep.lower (by omega) A c)

end SmallMachine1494Symbolic
