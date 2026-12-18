import SmallMachineUFront
import SmallMachineUSparse

/-!
# Identifying a repeated orbit of the alternative five-state machine

Once a state repeats, move along its cycle until the guard reaches the
bottom wire. Each pair of ticks from there cannot increase width. An
even first reading would decrease it strictly, contradicting the return
after two periods. The packed odd-streak lemma then determines the word.
-/

namespace SmallMachineU
open SmallMachineRegular

variable {x k : Nat}

private theorem shift_return (ret : orbit x k = x) (t : Nat) :
    orbit (orbit x t) k = orbit x t := by
  rw [← orbit_add, Nat.add_comm, orbit_add, ret]

private theorem first_pair (hx : 0 < x) (hs : Sparse x) :
    width (orbit x 2) + 2 = width x + 2*(x%2) := by
  have last := width_even (positive hx) hs.even_next
  have first := width_step hx
  change width (U (U x)) + 2 = _
  omega

private theorem pair_width (hx : 0 < x) (hs : Sparse x) (j : Nat) :
    width (orbit x (2*(j+1))) + 2 ≤ width x + 2*(x%2) := by
  induction j generalizing x with
  | zero => exact Nat.le_of_eq (first_pair hx hs)
  | succ j ih =>
    have le := ih (orbit_pos hx 2) hs.pair
    have eq := first_pair hx hs
    rw [Nat.mul_succ, Nat.add_comm (2*(j+1)), orbit_add]
    omega

private theorem periodic_odd (hx : 0 < x) (hs : Sparse x) (hk : 0 < k)
    (ret : orbit x k = x) : x % 2 = 1 := by
  have twice : orbit x (2*k) = x := by rw [Nat.two_mul, orbit_add, ret, ret]
  have le := pair_width hx hs (k-1)
  rw [show k-1+1 = k by omega, twice] at le
  omega

/-- A positive state supported on the even wires that returns to
itself after any positive number of ticks is exactly one. -/
theorem Sparse.periodic_one (hs : Sparse x) (hx : 0 < x) (hk : 0 < k)
    (ret : orbit x k = x) : x = 1 := by
  have pos := width_pos.mpr hx
  have fit : Fits (width x-1+1) x :=
    fun i hi => (top _ (width x-1) (by omega : width x = width x-1+1)).2 _ (by omega)
  apply hs.all_odd fit
  intro i _
  exact periodic_odd (orbit_pos hx _) (hs.pairs fit i).1 hk (shift_return ret _)

/-- Repetition, however established, suffices to reach one. -/
theorem repetition_hits_one {x i k : Nat} (hx : 0 < x) (hk : 0 < k)
    (eq : orbit x (i+k) = orbit x i) : ∃ t, orbit x t = 1 := by
  rw [orbit_add] at eq
  let n := width (orbit x i) - 1
  have pos := orbit_pos hx i
  have hw : width (orbit x i) = n+1 := by
    have := width_pos.mpr pos
    unfold n
    omega
  have sparse : Sparse (orbit (orbit x i) n) := alternating _ _ hw
  refine ⟨i+n, ?_⟩
  rw [orbit_add]
  exact sparse.periodic_one (orbit_pos pos n) hk (shift_return eq n)

end SmallMachineU
