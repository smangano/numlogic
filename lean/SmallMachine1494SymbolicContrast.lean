import SmallMachine1494SymbolicPathWitness

/-!
# Six incompatible cuts on the 43-tick path to 7464

The cuts here are chosen for this particular path. They need not occur
on every qualifying path. A positive control for the individual test
therefore coexists with a five-color cover of the compulsory cuts.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

/-- Each index counts the tags to the left of the cut. -/
private def split7464 : Fin 6 → Nat
  | 0 => 42
  | 1 => 29
  | 2 => 3
  | 3 => 30
  | 4 => 37
  | _ => 31

private def left7464 (i : Fin 6) := word7464.take (split7464 i)
private def right7464 (i : Fin 6) := word7464.drop (split7464 i)

/-- At least one direction of every distinct pair fails the filter. -/
private theorem incompatible : ∀ i j : Fin 6, i ≠ j →
    run6 0 (left7464 i ++ right7464 j) = 11 ∨
    run6 0 (left7464 j ++ right7464 i) = 11 := by
  decide +kernel

theorem word7464_not_five : ¬ WordColorable word7464 6 5 := by
  intro five
  have occur (i : Fin 6) : (left7464 i ++ right7464 i) <:+: word7464 := by
    rw [left7464, right7464, List.take_append_drop]
    exact List.infix_refl _
  obtain ⟨c, ok⟩ := five 6 left7464 right7464 occur
  let index (i : Nat) : Fin 6 := ⟨min i 5, by omega⟩
  obtain ⟨a, b, lt, le, same⟩ :=
    Recognizer.collision 5 (fun i => (c (index i)).val) (fun i => (c (index i)).isLt)
  have diff : index a ≠ index b := by
    intro eq
    have val := congrArg Fin.val eq
    simp only [index] at val
    omega
  have colors : c (index a) = c (index b) := Fin.ext same
  rcases incompatible _ _ diff with fail | fail
  · exact depth6_accepted (ok _ _ colors) fail
  · exact depth6_accepted (ok _ _ colors.symm) fail

theorem word7464_length : word7464.length = 43 := by decide +kernel

theorem word7464_depth : LiftDepth 6 word7464 :=
  accepted_depth6 (by decide +kernel)

theorem word7464_first : First 4096 0 word7464 7464 :=
  hits_first (by decide +kernel)

/-- The 43-tick positive control separates the two tests on cuts. -/
theorem contrast7464 : word7464.length = 43 ∧ First 4096 0 word7464 7464 ∧
    LiftDepth 6 word7464 ∧ ¬ WordColorable word7464 6 5 :=
  ⟨word7464_length, word7464_first, word7464_depth, word7464_not_five⟩

private def colors7464 : List (Fin 6) :=
  [3,4,3,2,1,2,1,3,4,0,5,0,2,1,2,1,4,3,4,4,0,1,2,1,1,4,0,3,4,0,1,4,4,4,4,0,1,3,4,4,4,0,5,3]

set_option maxHeartbeats 4000000 in
theorem word7464_six : WordColorable word7464 6 6 := by
  have checked : CheckSplits word7464 colors7464 := by unfold CheckSplits; decide +kernel
  exact checked.sound

/-- Two paths agree for exactly 32 ticks, both first cross 4096 at tick 43,
and have different chromatic numbers under the same six-lift filter. -/
theorem same_start_different_cost :
    word7464.take 32 = word7471.take 32 ∧ word7464.take 33 ≠ word7471.take 33 ∧
    (WordColorable word7464 6 6 ∧ ¬ WordColorable word7464 6 5) ∧
    (WordColorable word7471 6 5 ∧ ¬ WordColorable word7471 6 4) := by
  obtain ⟨_,first,valid⟩ := word7471_arrival
  exact ⟨by decide +kernel, by decide +kernel, ⟨word7464_six,word7464_not_five⟩,
    word7471_five,word_not_four first.path.1 (by decide) (by decide) valid⟩

end SmallMachine1494Symbolic
