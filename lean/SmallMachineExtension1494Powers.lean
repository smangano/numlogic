import SmallMachineExtension1494Cut

/-!
# Repeated CBA and ACB in the whole-integer test for 1494

A, B, C are states 0, 1, 2 in time order. Repeating CBA or ACB
equally often and appending a common suffix gives the same responses
on 0 through 3. Input 5 separates them for every positive repeat count.

These are statements about stacks. They do not assume or assert that
each pair occurs at the boundary of actual inputs.
-/

namespace SmallMachine1494.Extensions

open SmallMachineSlow SmallMachineGrowth
open SmallMachineCopyRaw (hf orbit no_repeat)

def blocks (w : List State) : Nat → List State
  | 0 => []
  | m+1 => w ++ blocks w m

/-- If a low part is fixed by one copy of a block, the same scanner
states act on the high part at each repetition. -/
theorem blocks_lift {w v : List State} {k t : Nat} (ht : t < 2^k)
    (h : split 1494 k w t = (v,t)) (m x : Nat) :
    stack 1494 (blocks w m) (t + 2^k*x) =
    t + 2^k * stack 1494 (blocks v m) x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    have e := (split_eq hf k w t x ht).2
    rw [h] at e
    rw [blocks, blocks, stack_append, e, ih, stack_append]

theorem cba_five (m x : Nat) :
    stack 1494 (blocks [2,1,0] m) (5 + 8*x) =
    5 + 8 * stack 1494 (blocks [1,1,1] m) x :=
  blocks_lift (k := 3) (t := 5) (by decide) (by decide +kernel) m x

theorem acb_five (m x : Nat) :
    stack 1494 (blocks [0,2,1] m) (5 + 8*x) =
    5 + 8 * stack 1494 (blocks [0,2,1] m) x :=
  blocks_lift (k := 3) (t := 5) (by decide) (by decide +kernel) m x

private theorem blocks_fix {w : List State} {x : Nat}
    (h : stack 1494 w x = x) (m : Nat) : stack 1494 (blocks w m) x = x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [blocks, stack_append, h, ih]

/-- Both triples act as three A scans on the upper part of even inputs. -/
theorem powers_even (m x : Nat) :
    stack 1494 (blocks [2,1,0] m) (2*x) =
    stack 1494 (blocks [0,2,1] m) (2*x) := by
  have left := blocks_lift (w := [2,1,0]) (v := [0,0,0]) (k := 1) (t := 0)
    (by decide) (by decide +kernel) m x
  have right := blocks_lift (w := [0,2,1]) (v := [0,0,0]) (k := 1) (t := 0)
    (by decide) (by decide +kernel) m x
  simpa only [Nat.zero_add, Nat.pow_one] using left.trans right.symm

/-- Two extra bits cannot separate any of these pairs. -/
theorem powers_agree (m : Nat) (suffix : List State) (t : Nat) (ht : t < 4) :
    stack 1494 (blocks [2,1,0] m ++ suffix) t =
    stack 1494 (blocks [0,2,1] m ++ suffix) t := by
  rw [stack_append, stack_append]
  apply congrArg (stack 1494 suffix)
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl|rfl|rfl|rfl
  · exact powers_even m 0
  · exact (blocks_fix (w := [2,1,0]) (x := 1) (by decide +kernel) m).trans
      (blocks_fix (w := [0,2,1]) (x := 1) (by decide +kernel) m).symm
  · exact powers_even m 1
  · exact (blocks_fix (w := [2,1,0]) (x := 3) (by decide +kernel) m).trans
      (blocks_fix (w := [0,2,1]) (x := 3) (by decide +kernel) m).symm

/-- The unshifted A scan on an odd input is the B scan on its high part.
This transports the previously proved nonrepetition of A to B. -/
theorem bbb_orbit (m x : Nat) :
    orbit (1 + 2*x) (3*m) = 1 + 2 * stack 1494 (blocks [1,1,1] m) x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    have step : orbit (1 + 2*x) 3 = 1 + 2 * stack 1494 [1,1,1] x :=
      blocks_lift (w := [0,0,0]) (v := [1,1,1]) (k := 1) (t := 1)
        (by decide) (by decide +kernel) 1 x
    rw [Nat.mul_succ, Nat.add_comm (3*m), SmallMachineCopyRaw.orbit_add,
      step, ih, blocks, stack_append]

/-- Input 5 distinguishes every positive power, even after any common suffix. -/
theorem powers_separate (m : Nat) (hm : 0 < m) (suffix : List State) :
    stack 1494 (blocks [2,1,0] m ++ suffix) 5 ≠
    stack 1494 (blocks [0,2,1] m ++ suffix) 5 := by
  rw [stack_append, stack_append]
  intro eq
  have same := stack_injective suffix eq
  have left : stack 1494 (blocks [2,1,0] m) 5 =
      5 + 8 * stack 1494 (blocks [1,1,1] m) 0 := cba_five m 0
  have right := blocks_fix (w := [0,2,1]) (x := 5) (by decide +kernel) m
  rw [left, right] at same
  apply no_repeat (x := 1) (by decide) 0 (3*m) (by omega)
  have e : orbit 1 (3*m) = 1 + 2 * stack 1494 (blocks [1,1,1] m) 0 := bbb_orbit m 0
  rw [e, orbit]
  omega

end SmallMachine1494.Extensions
