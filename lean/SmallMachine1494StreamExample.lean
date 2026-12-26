import SmallMachine1494Stream

/-!
# A length-two substitution eliminated by the repeated-block test

This example passes the finite stream decoder in SmallMachine1494StreamSearch.py.
The kernel verifies a different obstruction directly from the ten-fold expansion.
After 32 high bits (including the initial high one), the node value would
end with 44 copies of 010001000100, contradicting the strict bound 32+12.
-/

namespace SmallMachine1494StreamExample
open SmallMachineSlow SmallMachine1494Top SmallMachine1494Productive
open SmallMachine1494Stream SmallMachine1494RecordBlocks SmallMachine1494Branch

/-- A, B, C are scanner states. The symbols 0 through 7 here are
auxiliary substitution letters. -/
def subst : Nat → List Nat
  | 0 => [0,1]
  | 1 => [2,3]
  | 2 => [4,2]
  | 3 => [5,6]
  | 4 => [7,2]
  | 5 => [4,2]
  | 6 => [2,7]
  | _ => [7,2]

def color : Nat → Nat
  | 0 | 1 | 3 | 5 | 7 => 1
  | _ => 0

def expand : Nat → List Nat
  | 0 => [0]
  | n+1 => (expand n).flatMap subst

def candidate := ((expand 10).take 559).map color

/-- The leading one is implicit in the stream. -/
def pack (v : List Nat) := v.foldl (fun x b => 2*x+b) 1

def trace (w : Nat → Word) : Nat → List Nat
  | 0 => [digit (w 0)]
  | i+1 => trace w i ++ [digit (w (i+1))]

theorem trace_value {w : Nat → Word} (h : Chain w) (n : Nat) :
    pack (trace w n) = value (w n) := by
  induction n with
  | zero => rw [trace,h.start]; decide +kernel
  | succ n ih =>
    rw [trace,pack,List.foldl_append,List.foldl_cons,List.foldl_nil,← pack,ih,append_digit (h.edge n)]

private instance decCopies (m b : Nat) : (k y : Nat) → Decidable (Copies m b k y)
  | 0, _ => isTrue trivial
  | k+1, y => by
    rw [Copies]
    have := decCopies m b k (y / 2^m)
    infer_instance

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem repeat_block : Copies 12 1092 44 (pack candidate) := by decide +kernel

/-- No infinite solution can even begin with these 559 digits. -/
theorem excluded {w : Nat → Word} (h : Chain w) : trace w 558 ≠ candidate := by
  intro e
  have b : Blocks (value (w 558)) 0 12 44 := by
    refine ⟨1092,by decide,?_⟩
    rw [Nat.pow_zero,Nat.div_one,← trace_value h,e]
    exact repeat_block
  have node := h.nodes 558
  have size : width (value (w 558)) = 44*12+32 := by
    change SmallMachine1494RecordTree.height (w 558) = _
    rw [node.2.1,show (w 558).length = 559 from h.size 0 558]
  have := node_blocks node b (by decide) (by decide) size
  omega

end SmallMachine1494StreamExample
