import LatticeCounts

/-! Fixed points of the signed lattice map in any finite dimension.
The two reduced supports are the empty set and the singleton {-1}. -/

namespace Lattice2465

/-- Every fixed tuple has only zeros and minus ones. Up to permutation,
the number of minus ones specifies the tuple, including the all-zero case. -/
theorem counts_one (n : Nat) : Counts n 1 (n+1) := by
  have valid : ValidReps 1 [[-1], []] = true := by decide +kernel
  suffices complete : ∀ z : Fin n → Int, Least z 1 → ∃ t : Nat, t < 1 ∧
      ∃ xs ∈ [[-1], []], Supports (orbit z t) xs by
    simpa [binom] using counts_of_reps n valid complete
  intro z h
  have allowed (i : Fin n) : z i = 0 ∨ z i = -1 := by
    have fixed : C z i = z i := congrFun h.2.1 i
    unfold C at fixed
    split at fixed <;> dsimp only at fixed <;> omega
  refine ⟨0, by decide, ?_⟩
  by_cases neg : ∃ i, z i = -1
  · refine ⟨[-1], by simp, fun x hx => ?_⟩
    rw [orbit, List.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      exact (allowed i).resolve_left hx
    · rintro rfl
      exact neg
  · refine ⟨[], by simp, fun x hx => ?_⟩
    rw [orbit]
    refine iff_of_false ?_ (List.not_mem_nil)
    rintro ⟨i, rfl⟩
    exact neg ⟨i, (allowed i).resolve_left hx⟩

end Lattice2465
