import SmallMachine1494BoundaryWitness
import SmallMachine1494Swap
import SmallMachine1494SwapDepth

/-!
# Where a putative longer cycle under B must first disagree

Compare a column to its own time shift, including across the end of a
period. The lowest repeating position has a nonrepeating column immediately
below it. The four-pattern theorem applies there. A result for an arbitrary
lag lets us test the implication at lag 24 on D, where disagreement is real.
-/

namespace SmallMachine1494SwapOrbit
open ScannerDuality (steps Periodic)
open SmallMachine1494BoundaryInvariant
open SmallMachine1494BoundaryWitness (B B_repeats D D_return)
open SmallMachine1494Swap (TwoBelow Run SwapA)

def shift (l : Nat) (c : Column) : Column := fun t => c (t+l)

theorem shift_up (l : Nat) (c : Column) : up (shift l c) = shift l (up c) := by
  funext t
  simp only [up,shift,show t+1+l = t+l+1 by omega]

theorem shift_steps (l : Nat) (c : Column) (h : Nat) :
    steps up (shift l c) h = shift l (steps up c h) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [steps,ih,shift_up,steps]

theorem shift_cyclic {c : Column} (hc : Cyclic c) (l : Nat) : Cyclic (shift l c) := by
  obtain ⟨p,pos,rep⟩ := hc
  refine ⟨p,pos,fun t => ?_⟩
  rw [shift,shift,show t+p+l = t+l+p by omega,rep]

theorem shift_below {c : Column} (hc : TwoBelow c) (l : Nat) : TwoBelow (shift l c) := by
  obtain ⟨z,rfl⟩ := hc
  exact ⟨shift l z,by rw [shift_up,shift_up]⟩

variable {x h l j : Nat}

private theorem find_cut (bad : steps M.tick x l ≠ x) (top : Repeats (column x h) l) :
    ∃ j < h, ¬ Repeats (column x j) l ∧ Repeats (column x (j+1)) l := by
  induction h with
  | zero => exact (bad (bottom_iff.mp top)).elim
  | succ h ih =>
    by_cases r : Repeats (column x h) l
    · obtain ⟨j,lt,a,b⟩ := ih r
      exact ⟨j,by omega,a,b⟩
    · exact ⟨h,by omega,r,top⟩

/-- This is the highest disagreement. All higher columns agree at this lag. -/
structure Highest (x j l : Nat) : Prop where
  depth : 4 ≤ j
  differs : ¬ Repeats (column x j) l
  agrees : Repeats (column x (j+1)) l
  first : ∃ t, column x j t = column x j (t+l) ∧
    Run (column x j) (shift l (column x j)) (t+1)
  every : ∀ t, column x j t = column x j (t+l) →
    column x j (t+1) ≠ column x j (t+1+l) →
    Run (column x j) (shift l (column x j)) (t+1)
  gap : ∀ t, ∃ i < 4, column x j (t+i) = column x j (t+i+l)

theorem Highest.above (c : Highest x j l) {k : Nat} (lt : j < k) :
    Repeats (column x k) l := by
  induction lt with
  | refl => exact c.agrees
  | step _ ih => rw [column_succ]; exact ih.upward

theorem highest (cyc : Periodic M.tick x) (bad : steps M.tick x l ≠ x)
    (top : Repeats (column x h) l) : ∃ j < h, Highest x j l := by
  obtain ⟨j,lt,ne,eq⟩ := find_cut bad top
  obtain ⟨p,pos,ret⟩ := cyc
  have cy (i : Nat) : Cyclic (column x i) := ⟨p,pos,repeats ret i⟩
  have same : up (column x j) = up (shift l (column x j)) := by
    rw [shift_up,← column_succ]
    exact funext fun t => (eq t).symm
  have diff : column x j ≠ shift l (column x j) :=
    fun e => ne fun t => (congrFun e t).symm
  have dep : 4 ≤ j := by
    apply Nat.le_of_not_lt
    intro small
    apply diff
    rw [column_steps] at same ⊢
    rw [← shift_steps] at same ⊢
    exact SmallMachine1494SwapDepth.shallow (legal x)
      (fun t => legal x (t+l)) (cy 0) (shift_cyclic (cy 0) l) small same
  have two : TwoBelow (column x j) := by
    refine ⟨column x (j-2),?_⟩
    rw [← column_succ,← column_succ,show j-2+1+1=j by omega]
  have two' := shift_below two l
  have cy' := shift_cyclic (cy j) l
  exact ⟨j,lt,dep,ne,eq,SmallMachine1494Swap.exists_run two two' (cy j) cy' same diff,
    SmallMachine1494Swap.classify two two' (cy j) cy' same,
    SmallMachine1494Swap.no_four two two' (cy j) cy' same⟩

/-- Every counterexample under B, regardless of its period or height. -/
theorem under_B (cyc : Periodic M.tick x) (cut : column x h = B)
    (bad : steps M.tick x 48 ≠ x) : ∃ j < h, Highest x j 48 := by
  apply highest cyc bad
  rw [cut]
  intro t
  rw [show t+48=t+24+24 by omega,B_repeats,B_repeats]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
/-- At lag 24 on D, only phases 8 and 32 disagree at cut 27. -/
theorem D_check : ∀ t : Fin 48,
    column D 28 t.val = column D 28 ((t.val+24)%48) ∧
    (if t.val % 24 = 8 then SwapA (column D 27 t.val) (column D 27 ((t.val+24)%48))
     else column D 27 t.val = column D 27 ((t.val+24)%48)) := by
  decide +kernel

theorem D_control : Highest D 27 24 := by
  have lag : Repeats (column D 28) 24 := by
    intro t
    have e := (D_check ⟨t%48,by omega⟩).1
    change column D 28 (t%48) = column D 28 ((t%48+24)%48) at e
    rw [Nat.mod_add_mod] at e
    unfold column at *
    rwa [ScannerDuality.Scanner.cycle_steps D_return (t+24),
      ScannerDuality.Scanner.cycle_steps D_return t,eq_comm]
  have bad := fun e => (by decide : ¬ 48 ≤ 24)
    (SmallMachine1494BoundaryWitness.D_least.2.2 24 (by decide) e)
  obtain ⟨j,lt,c⟩ := highest ⟨48,by decide,D_return⟩ bad lag
  by_cases e : j = 27
  · exact e ▸ c
  have r := c.above (k := 27) (by omega) 8
  have ne : column D 27 8 ≠ column D 27 32 := by decide +kernel
  exact (ne r.symm).elim

end SmallMachine1494SwapOrbit
