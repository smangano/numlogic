import SmallMachine1494SymbolicCeiling
import SmallMachine1494SymbolicNoFive
import SmallMachine1494SymbolicBound

/-!
# Exactly four pairwise incompatible compulsory cuts

Every natural threshold from 32 to 4096 and every lift depth from four
to six has the same maximum. This conclusion restricts a proof method.
It gives no upper bound on the size of a symbolic reader. In particular,
a coloring argument can require more states than a clique does.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

/-- A free-boundary lift of a word restricts to one of each factor. -/
theorem LiftDepth.segment {d : Nat} {p w : List Tag}
    (h : LiftDepth d w) (sub : p <:+: w) : LiftDepth d p := by
  induction d generalizing p w with
  | zero => trivial
  | succ d ih =>
    obtain ⟨a,b,rfl⟩ := sub
    obtain ⟨v,r,proj,next⟩ := h
    rw [List.append_assoc] at proj
    obtain ⟨s,t,rfl,_,rest⟩ := project_split proj
    obtain ⟨u,z,rfl,left,_⟩ := project_split rest
    exact ⟨u, initial z r, left, ih next ⟨s,z,List.append_assoc ..⟩⟩

/-- Same cuts for every qualifying word. Incompatibility means that
at least one of the two splices has no d-level unrestricted lift. -/
def ForcedClique (H d n : Nat) : Prop :=
  ∃ u v : Fin n → List Tag, (∀ i, Compulsory H d (u i ++ v i)) ∧
    ∀ i j, i ≠ j → ¬ LiftDepth d (u i ++ v j) ∨ ¬ LiftDepth d (u j ++ v i)

theorem four_compulsory {H d : Nat} (high : 32 ≤ H) (deep : 4 ≤ d) :
    ForcedClique H d 4 := by
  obtain ⟨u,v,must,cross⟩ := four_on_each
  refine ⟨u,v,?_,?_⟩
  · intro i w z path big lifts
    exact must w z path (Nat.le_trans high big) (depth4_accepted (lifts.of_le deep)) i
  · intro i j ne
    rcases cross i j ne with h | h
    · exact Or.inl fun p => depth4_accepted (p.of_le deep) h
    · exact Or.inr fun p => depth4_accepted (p.of_le deep) h

/-- Extending a cut to a whole top word preserves all failed splices.
This avoids having to enumerate every cut of every shorter substring. -/
theorem no_five_compulsory {H d : Nat} (height : H ≤ 4096) (depth : d ≤ 6) :
    ¬ ForcedClique H d 5 := by
  rintro ⟨u,v,must,cross⟩
  have extend (i : Fin 5) : ∃ a b, (a ++ u i) ++ (v i ++ b) ∈ tops := by
    obtain ⟨t,mem,a,b,rfl⟩ := (must i).below_top height depth
    exact ⟨a,b,by simpa only [List.append_assoc] using mem⟩
  let a i := (extend i).choose
  let b i := (extend i).choose_spec.choose
  have fail (i j) (bad : ¬ LiftDepth d (u i ++ v j)) :
      run6 0 ((a i ++ u i) ++ (v j ++ b j)) = 11 := by
    apply Classical.byContradiction
    intro live
    apply bad
    apply ((accepted_depth6 live).of_le depth).segment
    exact ⟨a i, b j, by simp only [List.append_assoc]⟩
  apply no_five (fun i => a i ++ u i) (fun i => v i ++ b i)
    (fun i => (extend i).choose_spec.choose_spec)
  intro i j ne
  exact (cross i j ne).imp (fail i j) (fail j i)

/-- The interval is nonvacuous. No upper bound on path duration occurs
in either the positive or the negative statement. -/
theorem compulsory_plateau {H d : Nat} (lo : 32 ≤ H) (hi : H ≤ 4096)
    (shallow : 4 ≤ d) (deep : d ≤ 6) :
    (∃ w z, Path 0 w z ∧ H ≤ z ∧ LiftDepth d w) ∧
      ForcedClique H d 4 ∧ ¬ ForcedClique H d 5 := by
  obtain ⟨w,z,path,high,ok⟩ := reaching_example
  exact ⟨⟨w,z,path,Nat.le_trans hi high,ok.of_le deep⟩,
    four_compulsory lo shallow, no_five_compulsory hi deep⟩

end SmallMachine1494Symbolic
