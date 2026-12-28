import SmallMachine1494SymbolicSeparation
import SmallMachine1494SymbolicFixedDepth

/-!
# The limit of keeping a finite list of test depths

At a fixed depth K the subset construction can color every liftable
word with a uniform finite palette. Even varying the test depth below K
cannot exclude arbitrarily large budgets unless there is no eligible
liftable arrival at K in the first place.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

/-- Naming each cut separately works at every depth at which the
word itself survives. Assignments beyond the final cut are irrelevant. -/
theorem colors_by_position {k : Nat} {w : List Tag} (live : LiftDepth k w) :
    DeterministicColors w k (w.length+1) := by
  let c (i : Nat) : Fin (w.length+1) := ⟨min i w.length, by omega⟩
  have inj {i j : Nat} (hi : i ≤ w.length) (hj : j ≤ w.length) (same : c i = c j) :
      i = j := by
    simpa only [c, Nat.min_eq_left hi, Nat.min_eq_left hj] using congrArg Fin.val same
  refine ⟨c, ?_, ?_⟩
  · intro i j hi hj same _
    rw [inj (Nat.le_of_lt hi) (Nat.le_of_lt hj) same]
  · intro i j hi hj same
    rwa [inj hi hj same, List.take_append_drop]

/-- Both length and lift depth constrain an obstruction on a single
block. A failed lift filter is a different reason to reject a word. -/
theorem obstruction_size {k r : Nat} {w : List Tag} (live : LiftDepth k w)
    (bad : ¬ DeterministicColors w k r) : r ≤ w.length ∧ r < fixedPalette k := by
  constructor
  · exact Nat.le_of_not_lt fun h => bad ((colors_by_position live).widen h)
  · exact Nat.lt_of_not_ge fun h => bad ((fixed_depth_colors k live).widen h)

/-- Positive controls propagate toward smaller depths, larger
palettes and looser deadlines. -/
theorem control_blocks_smaller_depth {D K r d k s : Nat} {u : List Tag}
    (walk : Walk D (2^K) 1 2 D u) (paint : DeterministicColors (1 :: u) K r)
    (gap : D ≤ d) (depth : k ≤ K) (budget : r ≤ s) : ¬ Separated d k s :=
  fun sep => sep.mono gap depth budget walk paint

theorem bounded_depth_iff (K : Nat) :
    (∀ B : Nat, ∃ M k : Nat, B ≤ M ∧ k ≤ K ∧ Separated (3*M/2-2) k (M-1)) ↔
    ¬ ∃ (D : Nat) (u : List Tag), Walk D (2^K) 1 2 D u ∧ LiftDepth K (1 :: u) := by
  constructor
  · rintro many ⟨D,u,walk,valid⟩
    obtain ⟨r,paint⟩ := fixed_depth_bound K
    obtain ⟨M,k,large,depth,sep⟩ := many (D+r+2)
    exact control_blocks_smaller_depth walk (paint _ valid) (by omega) depth (by omega) sep
  · intro empty B
    refine ⟨B,K,Nat.le_refl B,Nat.le_refl K,?_⟩
    intro u walk paint
    obtain ⟨_,_,splice⟩ := paint
    exact empty ⟨_,u,walk,by simpa using splice 0 0 (Nat.zero_le _) (Nat.zero_le _) rfl⟩

end SmallMachine1494Symbolic
