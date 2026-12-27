import SmallMachine1494SymbolicSpacing
import SmallMachine1494SymbolicWide
import SmallMachine1494SymbolicCore
import SmallMachine1494SymbolicTwelveCover

/-!
# Twelve states are necessary for a full symbolic lift certificate

At depth fourteen, a reader with eleven states supplies a word with
fourteen-tick record gaps and at most ten live colors. The exhaustive
check excludes such a word. Its exceptional leaves are covered by the
same obstruction on a 69-label suffix. No SAT verdict is assumed.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

theorem Twelve.core_length : core.length = 69 := by decide +kernel

/-- The fifteen cuts exclude ten colors in any word containing the core,
including all three exceptions to the eleven-cut test. -/
theorem Twelve.factor_not_ten {w : List Tag} {d : Nat} (sub : core <:+: w) (hd : 14 ≤ d) :
    ¬ WordColorable w d 10 :=
  fun paint => core_not_ten depth14_accepted (paint.segment sub hd)

/-- The schedule is counted from the first departure to row one.
All subsequent returns to zero are allowed. -/
theorem record_not_ten {u : List Tag} (walk : Walk 14 16384 1 2 14 u)
    (valid : LiftDepth 14 (1 :: u)) : ¬ WordColorable (1 :: u) 14 10 :=
  Twelve.covered ⟨depth14_accepted, Twelve.core_not_ten depth14_accepted⟩ u walk valid

/-- Full closure is used in the spacing argument. The normalized
word need only occur inside an accepted word. -/
theorem Recognizer.at_least_twelve {m : Nat} (A : Recognizer m) (c : Certificate A.accepts) :
    12 ≤ m := by
  by_cases small : m ≤ 11
  · obtain ⟨u, walk, _, valid, paint⟩ := A.spaced_word c small (by decide) 14 (by decide)
    exact (record_not_ten walk valid paint).elim
  · omega

end SmallMachine1494Symbolic
