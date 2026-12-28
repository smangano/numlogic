import SmallMachine1494SymbolicPalette

/-!
# Cut colors on one qualifying word

Each word can supply its own set of cuts. A reader accepting that word
and passing the factor test must be able to color every such set with
its live states. The transfer uses only the last word of a single chain.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

/-- All cuts in a given family occur somewhere in the same word.
A coloring permits all directed crossings within each color. -/
def WordColorable (w : List Tag) (d r : Nat) : Prop :=
  ∀ (n : Nat) (u v : Fin n → List Tag), (∀ i, (u i ++ v i) <:+: w) →
    ∃ c : Fin n → Fin r, ∀ i j, c i = c j → LiftDepth d (u i ++ v j)

/-- Shortening the word and lowering the test depth preserve colorability. -/
theorem WordColorable.segment {w a : List Tag} {d k r : Nat}
    (h : WordColorable w k r) (sub : a <:+: w) (le : d ≤ k) : WordColorable a d r := by
  intro n u v occur
  obtain ⟨c,ok⟩ := h n u v fun i => (occur i).trans sub
  exact ⟨c, fun i j same => (ok i j same).of_le le⟩

theorem WordColorable.mono_colors {w : List Tag} {d r s : Nat}
    (h : WordColorable w d r) (le : r ≤ s) : WordColorable w d s := by
  intro n u v occur
  obtain ⟨c,ok⟩ := h n u v occur
  refine ⟨fun i => Fin.castLE le (c i), ?_⟩
  intro i j same
  exact ok i j (Fin.ext (congrArg (@Fin.val s) same))

/-- The seven previously known cuts give a baseline on every word. -/
theorem word_not_four {w : List Tag} {z d : Nat} (path : Path 0 w z)
    (high : 32 ≤ z) (deep : 4 ≤ d) (valid : LiftDepth d w) : ¬ WordColorable w d 4 := by
  intro four
  obtain ⟨u,v,required,impossible⟩ := seven_on_each
  obtain ⟨c,ok⟩ := four 7 u v (required w z path high (depth4_accepted (valid.of_le deep)))
  exact impossible c fun i j bad same => depth4_accepted ((ok i j same).of_le deep) bad

namespace Recognizer
variable {m k : Nat} {A : Recognizer m}

/-- A reader passing a positive-depth test has at least one dead state.
The other states give a coloring on each accepted word. -/
theorem Passes.word_colorable (p : A.Passes k) (pos : 1 ≤ k)
    {w : List Tag} (mem : A.accepts w) : WordColorable w k (m-1) := by
  have missing : ¬ Factors A.accepts [3,1] := by
    intro h
    obtain ⟨v,r,eq,_⟩ := (p.2 _ h).of_le pos
    have ok := (project_avoids v r).1
    rw [eq] at ok
    exact Bool.noConfusion ok.2
  intro n u v occur
  have factors (i : Fin n) : Factors A.accepts (u i ++ v i) := by
    obtain ⟨x,y,eq⟩ := occur i
    exact ⟨x,y,eq.symm ▸ mem⟩
  obtain ⟨c,splice⟩ := A.color_factors missing u v factors
  exact ⟨c,fun i j same => p.2 _ (splice i j same)⟩

/-- The cuts ruling out r colors may depend on the path. A single
passing reader at the given depth suffices for this conditional bound. -/
theorem Passes.individual_bound {H d r : Nat} (p : A.Passes k) (pos : 1 ≤ k)
    (height : H ≤ 2^k) (depth : d ≤ k)
    (costly : ∀ w z, Path 0 w z → H ≤ z → LiftDepth d w → ¬ WordColorable w d r) :
    r + 2 ≤ m := by
  obtain ⟨w,stage⟩ := p.1
  obtain ⟨mem,z,path,high⟩ := stage.endpoint
  have factor : Factors A.accepts w := ⟨[],[],by simpa⟩
  have impossible := costly w z path (Nat.le_trans height high) ((p.2 _ factor).of_le depth)
  have colors := (p.word_colorable pos mem).segment (List.infix_refl w) depth
  by_cases small : m-1 ≤ r
  · exact (impossible (colors.mono_colors small)).elim
  · omega

end Recognizer
end SmallMachine1494Symbolic
