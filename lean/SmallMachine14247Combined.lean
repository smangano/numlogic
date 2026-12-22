import SmallMachine14247Suffix

/-!
# An eight-state suffix and two factor tests still admit a late output

This is one certificate for the width-23 test. The witness is a list
of scanner states, not a seed. The all-width deadline is still open.
-/

namespace SmallMachine14247.Combined
open SmallMachineSlow SmallMachineGrowth

/-- Each five-letter block occurs somewhere in a padded list at width ≤ 16.
Different blocks may have different source inputs. -/
def Pooled (s : List State) : Prop :=
  ∀ i : Fin (s.length - 4), ∃ n x j : Nat, n ≤ 16 ∧ x < 2^n ∧ j+5 ≤ n ∧
    (s.drop i.val).take 5 = ((start 14247 x n).drop j).take 5

/-- Three identical consecutive triples are allowed only if constant. -/
def NoTriple (s : List State) : Prop :=
  ∀ i : Fin (s.length - 8),
    let w := s.drop i.val
    let t := w.take 3
    w.take 9 = t ++ t ++ t → t = List.replicate 3 (t.headD 0)

def Admitted (s : List State) : Prop :=
  Pooled s ∧ NoTriple s ∧ SuffixOK 8 s

/-- BAAACBCCCBCCBCCCBCBCCCB in time order. -/
def witness : List State :=
  [1,0,0,0,2,1,2,2,2,1,2,2,1,2,2,2,1,2,1,2,2,2,1]

/-- For each of the 19 offsets, a (width, input) pair whose state list
already begins with the required block. -/
private def source (i : Nat) : Nat × Nat :=
  [(6,28),(9,281),(8,132),(7,72),(6,4),(5,8),(8,9),(7,25),(5,25),
   (9,153),(7,25),(6,4),(5,8),(8,9),(8,4),(7,97),(6,16),(6,4),(5,8)].getD i (0,0)

theorem pooled : Pooled witness := by
  have cert : ∀ i : Fin (witness.length - 4),
      let p := source i.val
      p.1 ≤ 16 ∧ p.2 < 2^p.1 ∧ 5 ≤ p.1 ∧
        (witness.drop i.val).take 5 = (start 14247 p.2 p.1).take 5 := by
    decide +kernel
  intro i
  exact ⟨(source i.val).1, (source i.val).2, 0, cert i⟩

theorem admitted : Admitted witness := by
  refine ⟨pooled, ?_, ?_⟩
  · unfold NoTriple
    decide +kernel
  · unfold SuffixOK Reachable
    exact ⟨193, by decide +kernel, by decide +kernel⟩

/-- The ninth state from the end exposes the incompatibility.
All 512 possible inputs are checked, including those padded with zeros. -/
theorem fails_nine : ¬ SuffixOK 9 witness := by
  have bad : ∀ x : Fin 512, start 14247 x.val 9 ≠ witness.drop 14 := by
    decide +kernel
  rintro ⟨x,hx,h⟩
  exact bad ⟨x,hx⟩ h

theorem unreachable : ¬ Reachable witness :=
  fun h => fails_nine (h.suffixOK 9)

theorem trajectory :
    stack 14247 witness 0 = 7665571 ∧
    run 14247 7665571 26 = 509 ∧ run 14247 7665571 35 = 10 ∧
    run 14247 7665571 36 = 29 := by
  decide +kernel

theorem first_hit :
    OnCycle (run 14247 (stack 14247 witness 0) 36) ∧
    ∀ t < 36, ¬ OnCycle (run 14247 (stack 14247 witness 0) t) := by
  rw [trajectory.1]
  constructor
  · rw [trajectory.2.2.2]; decide
  · intro t lt hit
    have miss : ¬ OnCycle (run 14247 7665571 35) := by rw [trajectory.2.2.1]; decide
    exact miss (onCycle_mono hit (by omega))

theorem insufficient :
    ¬ ∀ s : List State, s.length = 23 → Admitted s →
      OnCycle (run 14247 (stack 14247 s 0) (s.length + 3)) :=
  fun h => first_hit.2 26 (by decide) (h witness rfl admitted)

end SmallMachine14247.Combined
