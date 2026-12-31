import D217Proof

/-!
# The width shortcut in the public 40338 control

Only for the altered fold in Claude's D2.18 review. It adds one per bit
plus a nonnegative terminal charge. The proof for phased inputs uses no
submitted lemma. For the other inputs we still need entry and addition
of run times. No argument here establishes the proposed bound itself.
-/

namespace D219
open SmallMachineSlow Proposal

private theorem covers (u k : Nat) : u < 2 ^ u_height k u := by
  induction u using Nat.strongRecOn generalizing k with
  | ind u ih =>
    by_cases z : u = 0
    · subst u
      exact Nat.two_pow_pos _
    have tail := ih (u/2) (by omega) (1-k)
    have next : u_height k u = 1 + u_height (1-k) (u/2) := by
      unfold u_height
      rw [D218.foldStep _ _ u (by omega)]
      simp [u_heightRead]
    rw [next, Nat.add_comm, Nat.pow_succ]
    omega

theorem fits (x : Nat) : x < 4 * 2 ^ u_H x := by
  have upper := covers (x/4) (x%2)
  unfold u_H
  omega

theorem phased (bound : u_boundH) (x : Nat) (hx : u_good x) :
    ∃ i j, i < j ∧ run D216.code x i = run D216.code x j := by
  obtain ⟨m, cap⟩ := bound x hx
  apply SmallMachineBound.repeat_of_bounded
  refine ⟨4 * 2 ^ m, ?_⟩
  intro t
  exact Nat.le_trans (Nat.le_of_lt (fits _))
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) (cap t)))

theorem shortcut (bound : u_boundH) : D216.Target := by
  refine ⟨D216.valid, ?_⟩
  intro x
  obtain ⟨t, hit⟩ := u_entry x
  rcases hit with zero | good
  · refine ⟨t, t+1, Nat.lt_succ_self _, ?_⟩
    change run D216.code x t = tick D216.code (run D216.code x t)
    rw [zero]
    decide +kernel
  · obtain ⟨i, j, lt, same⟩ := phased bound _ good
    refine ⟨t+i, t+j, by omega, ?_⟩
    change run D216.code x (t+i) = run D216.code x (t+j)
    rw [u_runAdd, u_runAdd x t j]
    exact same

end D219
