import SmallMachine1494BoundaryProjection

/-!
# Cut 27 of D as a control

The boundary itself has least period 48. The exact rank table and the
phase-zero uniqueness check are external computations. Here we identify
their consequences for *all* integer completions, with no height bound.
-/

namespace SmallMachine1494BoundaryControl
open ScannerDuality (steps Periodic Least)
open SmallMachine1494BoundaryInvariant
open SmallMachine1494BoundaryRanks
open SmallMachine1494BoundaryProjection (block_high)
open SmallMachine1494BoundaryWitness (D D_return D_matches B_dvd)

abbrev cut := column D 27

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem different : cut 8 ≠ cut 32 := by decide +kernel

theorem cut_dvd {p : Nat} (r : Repeats cut p) : 48 ∣ p := by
  have more (k : Nat) : Repeats (column D (27+k)) p := by
    induction k with
    | zero => exact r
    | succ k ih => rw [← Nat.add_assoc,column_succ]; exact ih.upward
  have small := more 128
  change Repeats (column D 155) p at small
  rw [D_matches] at small
  have dv := B_dvd small
  apply Classical.byContradiction
  intro h
  have pos : (8+p)%48 = 32 := by omega
  apply different
  rw [← r 8]
  unfold cut column
  rw [ScannerDuality.Scanner.cycle_steps D_return (8+p),pos]

theorem period_eq (C : Certificate cut 48 51) {x p h : Nat} (l : Least M.tick x p)
    (matchCut : column x h = cut) : p = 48 :=
  Nat.dvd_antisymm (C.invariant.period_dvd l matchCut)
    (cut_dvd (matchCut ▸ repeats l.2.1 h))

/-- The final phase-zero check by the Python verifier. Only vertices
that survive both rank tests need to be identified. -/
def OnlyD (C : Certificate cut 48 51) : Prop :=
  ∀ k, k < 51 → ∀ v, v < 2^(k+1) →
    C.free (k+1) 0 v = 0 → C.bottom (k+1) 0 v = 0 →
    k+1 = 27 ∧ v = D % 2^27

theorem unique {C : Certificate cut 48 51} (one : OnlyD C) {x h : Nat}
    (cyc : Periodic M.tick x) (matchCut : column x h = cut)
    (top : high x h 0 = high D 27 0) : h = 27 ∧ x = D := by
  obtain ⟨p,hp,ret⟩ := cyc
  have periodic : Cyclic (column x 0) := ⟨p,hp,repeats ret 0⟩
  rw [column_steps] at matchCut
  cases h with
  | zero =>
    have eq : column x 0 = cut := matchCut
    exact (C.nontrivial (eq ▸ legal x)).elim
  | succ k =>
    obtain ⟨lt,live⟩ := C.survive periodic matchCut
    have good := C.bottom_zero periodic (legal x) matchCut
    obtain ⟨height,lo⟩ := one k (by omega) _ (block_lt _ _ _) (live 0) (good 0)
    rw [block_high,height] at lo
    rw [height] at top
    simp only [high,steps,Nat.pow_zero,Nat.div_one] at lo
    change x / 2^27 = D / 2^27 at top
    refine ⟨height,?_⟩
    calc
      x = x % 2^27 + 2^27 * (x / 2^27) := (Nat.mod_add_div _ _).symm
      _ = D := by rw [lo,top,Nat.mod_add_div]

end SmallMachine1494BoundaryControl
