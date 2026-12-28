import SmallMachine1494SymbolicPathWitness

/-!
# Measuring a single endpoint of an accepted chain

For a depth k test, the maximum permitted language is LiftDepth k.
The reader's language is contained in it. A lower bound for every
endpoint of a k-stage chain in that language therefore applies to the
reader. For k = 5, 6, the exact minimum endpoint color count is five.
This does not require a bound on waits and does not combine cuts from
different members of the chain.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

theorem Stage.weaken {k : Nat} {w : List Tag} {L M : List Tag → Prop}
    (s : Stage L k w) (sub : ∀ v, L v → M v) : Stage M k w := by
  induction s with
  | base mem => exact .base (sub _ mem)
  | lift _ mem init eq ih => exact .lift ih (sub _ mem) init eq

/-- Claude's per-chain lower bound, applied to the last word of the
chain. Other accepted words are allowed to be fictitious. -/
theorem Recognizer.Passes.stage_color_bound {m k r : Nat} {A : Recognizer m}
    (p : A.Passes k) (pos : 1 ≤ k)
    (costly : ∀ w, Stage (LiftDepth k) k w → ¬ WordColorable w k r) :
    r + 2 ≤ m := by
  obtain ⟨w,chain⟩ := p.1
  have big := costly w (chain.weaken fun v mem => p.2 v ⟨[],[],by simpa⟩)
  have colors := p.word_colorable pos chain.endpoint.1
  by_cases small : m-1 ≤ r
  · exact (big (colors.mono_colors small)).elim
  · omega

/-- Two prefixes of the cheap example arise as actual stages.
All words in both chains meet the six-lift test. -/
private theorem two_chains :
    Stage (LiftDepth 6) 5 (word7471.take 15) ∧
    Stage (LiftDepth 6) 6 (word7471.take 19) := by
  have s0 : Stage (LiftDepth 6) 0 [1] :=
    .base (accepted_depth6 (by decide +kernel))
  have s1 : Stage (LiftDepth 6) 1 [1,3,0,1,2] :=
    .lift (d := 4) (r := 1) s0 (accepted_depth6 (by decide +kernel)) rfl (by decide +kernel)
  have s2 : Stage (LiftDepth 6) 2 [1,3,0,1,2,2,1,2,3] :=
    .lift (d := 4) (r := 1) s1 (accepted_depth6 (by decide +kernel)) rfl (by decide +kernel)
  have s3 : Stage (LiftDepth 6) 3 [1,3,0,1,2,2,1,2,3,3,2,3,2] :=
    .lift (d := 4) (r := 0) s2 (accepted_depth6 (by decide +kernel)) rfl (by decide +kernel)
  have s4 : Stage (LiftDepth 6) 4 [1,2,2,1,2,3,3,2,3,2,1,0,2,0] :=
    .lift (d := 1) (r := 1) s3 (accepted_depth6 (by decide +kernel)) rfl (by decide +kernel)
  have t4 : Stage (LiftDepth 6) 4 [1,3,0,1,2,2,1,2,3,3,2,3,2,1,0,2,0] :=
    .lift (d := 4) (r := 1) s3 (accepted_depth6 (by decide +kernel)) rfl (by decide +kernel)
  have t5 : Stage (LiftDepth 6) 5 [1,2,2,1,2,3,3,2,3,2,1,0,2,0,2,3,0,3] :=
    .lift (d := 1) (r := 0) t4 (accepted_depth6 (by decide +kernel)) rfl (by decide +kernel)
  exact ⟨.lift (d := 1) (r := 0) s4 (accepted_depth6 (by decide +kernel)) rfl (by decide +kernel),
    .lift (d := 1) (r := 0) t5 (accepted_depth6 (by decide +kernel)) rfl (by decide +kernel)⟩

theorem stage_minimum_five {k : Nat} (lo : 5 ≤ k) (hi : k ≤ 6) :
    (∀ w, Stage (LiftDepth k) k w → ¬ WordColorable w k 4) ∧
    (∃ w, Stage (LiftDepth k) k w ∧ WordColorable w k 5) := by
  constructor
  · intro w s
    obtain ⟨valid,_,path,big⟩ := s.endpoint
    have high : 32 ≤ _ := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) lo) big
    exact word_not_four path high (by omega) valid
  · rcases (show k = 5 ∨ k = 6 by omega) with rfl | rfl
    · exact ⟨_,two_chains.1.weaken (fun _ h => h.of_le hi),
        word7471_five.segment (List.take_prefix 15 _).isInfix hi⟩
    · exact ⟨_,two_chains.2,word7471_five.segment (List.take_prefix 19 _).isInfix hi⟩

end SmallMachine1494Symbolic
