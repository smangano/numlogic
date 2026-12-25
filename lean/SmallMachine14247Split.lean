import SmallMachine14247Finite
import SmallMachine14247Boundary

/-!
# The upper and lower parts after 22 ticks cannot be certified independently

At width 24 the first 22 scans leave two low output bits below the part
generated on the zero tail. Both projections below are attained by full
24-bit seeds. Combining them admits a value that would miss tick 51.
The exact width-24 theorem excludes it from the real image.
-/

namespace SmallMachine14247.Split
open SmallMachineSlow
open SmallMachineGrowth (start stack)
open SmallMachineRegular (width)
open SmallMachinePump (run_add)

theorem sources :
    width 12369028 = 24 ∧ run 14247 12369028 22 = 244669 ∧
    width 8679696 = 24 ∧ run 14247 8679696 22 = 3 := by
  decide +kernel

theorem trajectory :
    4 * (244669 / 4) + 3 % 4 = 244671 ∧
    run 14247 244671 29 = 379 ∧
    run 14247 244671 32 = 10 ∧ run 14247 244671 33 = 29 := by
  decide +kernel

theorem first_hit :
    OnCycle (run 14247 244671 33) ∧
    ∀ t < 33, ¬ OnCycle (run 14247 244671 t) := by
  constructor
  · rw [trajectory.2.2.2]; decide
  · intro t ht hit
    have miss : ¬ OnCycle (run 14247 244671 32) := by rw [trajectory.2.2.1]; decide
    exact miss (onCycle_mono hit (by omega))

/-- A real seed, even allowing leading zeros, would put this word
on a known cycle in at most 51 - 22 = 29 further ticks. -/
theorem unreachable (x : Nat) (hx : width x ≤ 24) : run 14247 x 22 ≠ 244671 := by
  intro eq
  have hit : OnCycle (run 14247 x (22+29)) := onCycle_mono (deadline24 x hx) (by omega)
  rw [run_add, eq] at hit
  exact first_hit.2 29 (by decide) hit

/-- Any independent tests covering the real projections admit a late
combination. They can be arbitrarily complicated and need not be computable. -/
theorem insufficient (high lowBits : Nat → Prop)
    (cover : ∀ x, width x = 24 →
      high (run 14247 x 22 / 4) ∧ lowBits (run 14247 x 22 % 4)) :
    ¬ ∀ h l, high h → lowBits l → l < 4 → OnCycle (run 14247 (4*h + l) 29) := by
  intro safe
  have hi := (cover 12369028 sources.1).1
  have lo := (cover 8679696 sources.2.2.1).2
  rw [sources.2.1] at hi
  rw [sources.2.2.2] at lo
  have hit := safe _ _ hi lo (by decide)
  rw [trajectory.1] at hit
  exact first_hit.2 29 (by decide) hit

/-- The same splice in scanner states. At the width-24 cut the mixed
list has already performed two further ticks on the artificial value. -/
theorem mixed_stack :
    stack 14247 ((start 14247 12369028 24).take 22 ++
      (start 14247 8679696 24).drop 22) 0 = run 14247 244671 2 := by
  decide +kernel

/-- Even keeping all the states within each piece at the cut is insufficient
if their compatibility is forgotten. This refutes the finish obligation
of `deadline_of_invariant` for any such independent predicates. -/
theorem independent_lists (front back : List State → Prop)
    (cover : ∀ x, width x = 24 →
      front ((start 14247 x 24).take 22) ∧ back ((start 14247 x 24).drop 22)) :
    ¬ ∀ a b, a.length = 22 → b.length = 2 → front a → back b →
        OnCycle (run 14247 (stack 14247 (a ++ b) 0) (24+3)) := by
  intro safe
  have hit := safe ((start 14247 12369028 24).take 22) ((start 14247 8679696 24).drop 22)
    (by decide +kernel) (by decide +kernel)
    (cover _ sources.1).1 (cover _ sources.2.2.1).2
  rw [mixed_stack, ← run_add] at hit
  exact first_hit.2 29 (by decide) hit

end SmallMachine14247.Split
