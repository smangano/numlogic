import SmallMachine1494StreamExample

/-!
# Two nonuniform substitutions with a common impossible prefix on 1494

Each table starts from letter 0 and maps it to a word beginning in 0.
Ten parallel rounds suffice to expose 520 coded digits in both cases.
Below the first 29 high bits (including the initial high one), the
prefix contains 41 copies of 010001000100. The strict bound is 29+12.
-/

namespace SmallMachine1494VariableExample
open SmallMachine1494Top SmallMachine1494Productive SmallMachine1494Stream
open SmallMachine1494RecordBlocks SmallMachine1494Branch
open SmallMachine1494StreamExample (pack trace trace_value)

def firstRule : Nat → List Nat
  | 0 => [0,1]
  | 1 => [2,3]
  | 2 => [4,2]
  | 3 => [5,6]
  | 4 => [7,2]
  | 5 => [4]
  | 6 => [7,4]
  | _ => [7,2]

def secondRule : Nat → List Nat
  | 0 => [0,1,2]
  | 1 => [3,4,2]
  | 2 | 3 => [3,5]
  | 4 => [2,2,2]
  | _ => [2,5]

def secondColor : Nat → Nat
  | 0 | 1 | 3 => 1
  | _ => 0

def expand (rule : Nat → List Nat) : Nat → List Nat
  | 0 => [0]
  | n+1 => (expand rule n).flatMap rule

/-- The first coding is 11010101, the same as in the uniform example. -/
def first := ((expand firstRule 10).take 520).map SmallMachine1494StreamExample.color

def second := ((expand secondRule 10).take 520).map secondColor

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem same_prefix : first.length = 520 ∧ first = second := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem repeat_block : Copies 12 1092 41 (pack first) := by decide +kernel

/-- Neither prefix can begin the terminal stream of an infinite branch. -/
theorem excluded {w : Nat → Word} (h : Chain w) :
    trace w 519 ≠ first ∧ trace w 519 ≠ second := by
  rw [← same_prefix.2, and_self]
  intro e
  have b : Blocks (value (w 519)) 0 12 41 := by
    refine ⟨1092,by decide,?_⟩
    rw [Nat.pow_zero,Nat.div_one,← trace_value h,e]
    exact repeat_block
  have node := h.nodes 519
  have size : width (value (w 519)) = 41*12+29 := by
    change SmallMachine1494RecordTree.height (w 519) = _
    rw [node.2.1,show (w 519).length = 520 from h.size 0 519]
  have := node_blocks node b (by decide) (by decide) size
  omega

end SmallMachine1494VariableExample
