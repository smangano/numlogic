import LatticePeriodBase

/-!
# Return times and shifts of a lattice orbit

At any phase on a periodic orbit the set of return times is unchanged.
This lets a search use a convenient rotation without assuming it starts
on a particular tuple of a cycle.
-/

namespace Lattice2465

variable {n : Nat} {z : Fin n → Int}

theorem orbit_add (z : Fin n → Int) (s t : Nat) :
    orbit z (s+t) = orbit (orbit z s) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc, orbit, ih, orbit]

theorem cycle_add {p : Nat} (h : orbit z p = z) (t : Nat) :
    orbit z (t+p) = orbit z t := by
  rw [Nat.add_comm, orbit_add, h]

theorem cycle_mod {p : Nat} (h : orbit z p = z) (t : Nat) :
    orbit z (t%p) = orbit z t := by
  have laps (k : Nat) : orbit z (t%p + p*k) = orbit z (t%p) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, cycle_add h, ih]
  have eq := laps (t / p)
  rw [Nat.mod_add_div] at eq
  exact eq.symm

theorem period_shift {p : Nat} (hp : 0 < p) (h : orbit z p = z) (s d : Nat) :
    orbit (orbit z s) d = orbit z s ↔ orbit z d = z := by
  constructor
  · intro shifted
    have back : orbit (orbit z s) (p-s%p) = z := by
      rw [← cycle_mod h s, ← orbit_add, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt s hp)), h]
    have ret := cycle_add shifted (p-s%p)
    rw [orbit_add (orbit z s) _ d, back] at ret
    exact ret
  · intro ret
    rw [← orbit_add, cycle_add ret]

theorem Least.shift {p : Nat} (h : Least z p) (s : Nat) :
    Least (orbit z s) p := by
  exact ⟨h.1, (period_shift h.1 h.2.1 s p).mpr h.2.1,
    fun d hd lt ret => h.2.2 d hd lt ((period_shift h.1 h.2.1 s d).mp ret)⟩

theorem Least.unique {p q : Nat} (hp : Least z p) (hq : Least z q) : p = q := by
  rcases Nat.lt_trichotomy p q with lt | eq | gt
  · exact False.elim (hq.2.2 p hp.1 lt hp.2.1)
  · exact eq
  · exact False.elim (hp.2.2 q hq.1 gt hq.2.1)

theorem Least.nonzero {p : Nat} (h : Least z p) (h1 : 1 < p) : ∃ i, z i ≠ 0 := by
  apply Classical.byContradiction
  intro hn
  have zero (i : Fin n) : z i = 0 := by
    have := not_exists.mp hn i
    omega
  apply h.2.2 1 (by decide) h1
  change C z = z
  funext i
  unfold C
  split <;> simp [zero]

theorem list_realized {n : Nat} (w : List Int) (h : w.length = n) :
    ∃ z : Fin n → Int, List.ofFn z = w := by
  subst n
  exact ⟨_, List.ofFn_getElem⟩

end Lattice2465
