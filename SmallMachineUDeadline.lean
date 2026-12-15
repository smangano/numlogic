import SmallMachineUConvergence

/-!
# The inverse tree of 1 contains entire binary intervals

Widths change by an odd amount per tick. Thus all inputs of one width
enter 1 at times of the same parity. Once the convergence deadline has
passed, the entire interval reaches the same point of the two-cycle.
-/

namespace SmallMachineU
open SmallMachineRegular

theorem returns (k : Nat) : orbit 1 (2*k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,orbit_add,ih,orbit,orbit,orbit,trivial_cycle.1,trivial_cycle.2]

theorem level_parity {x t : Nat} (h : orbit x t = 1) :
    (t+1)%2 = width x%2 := by
  have pos : 0 < x := by
    by_cases z : x = 0
    · subst x
      have zero (i : Nat) : orbit 0 i = 0 := by
        induction i with
        | zero => rfl
        | succ i ih => rw [orbit,ih,even_U (by decide)]
      rw [zero] at h
      contradiction
    omega
  have := clock pos t
  rw [h,show width 1 = 1 by decide +kernel] at this
  omega

theorem level_iff {x n t : Nat} (hx : 0 < x) (hw : width x = n)
    (late : n*(n+2) ≤ t+1) :
    orbit x t = 1 ↔ (t+1)%2 = n%2 := by
  constructor
  · intro h; rw [level_parity h,hw]
  intro same
  obtain ⟨i,hi,hit⟩ := bounded_time hx
  have p := level_parity hit
  rw [hw] at hi p
  rw [show t = i+2*((t-i)/2) by omega,orbit_add,hit,returns]

theorem simultaneous {x n : Nat} (hx : 0 < x) (hw : width x = n) :
    orbit x (n*(n+2)-1) = 1 := by
  have hn : 0 < n := hw ▸ width_pos.mpr hx
  have pos : 0 < n*(n+2) := Nat.mul_pos hn (by omega)
  rw [level_iff hx hw (by omega), Nat.sub_add_cancel pos,Nat.mul_mod,Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one n with e|e <;> rw [e] <;> decide

end SmallMachineU
