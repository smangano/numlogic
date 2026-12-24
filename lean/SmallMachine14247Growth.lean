import Lean.Elab.Term
import SmallMachine14247Oscillator

/-!
# Ten passes through the deletion-free scanner add at most twelve cells

A column through ten copies of the scanner changes the stack of states.
The certificate is a finite set of stacks, stored as a ternary trie.
Only three properties are needed: it contains the initial stack, is closed
under each input bit, and emits less than 4096 on an all-zero tail.
The kernel checks these properties, including both successors at every leaf.
-/

namespace SmallMachine14247
open SmallMachineSlow

namespace Column

open SmallMachineGrowth (stack feed stack_step feed_bit)

def move (s : List State) (b : Nat) := (feed 14247 s b).1

theorem step (qs : List State) (x : Nat) :
    stack 14247 qs x / 2 = stack 14247 (move qs (x%2)) (x/2) := by
  have hb := feed_bit 14247 qs (x%2) (Nat.mod_lt _ (by decide))
  rw [stack_step flushes, move]
  omega

theorem start (n x : Nat) : stack 14247 (List.replicate n 2) x = iterG x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, stack, ih, Nat.add_comm n 1, iterG_add]
    rfl

inductive Trie where
  | empty
  | leaf
  | node (a b c : Trie)

open Trie

def mem : Trie → List State → Bool
  | leaf, [] => true
  | node a b c, q :: qs =>
    if q.val = 0 then mem a qs else if q.val = 1 then mem b qs else mem c qs
  | _, _ => false

def visit (f : List State → Bool) : Trie → List State → Bool
  | empty, _ => true
  | leaf, p => f p
  | node a b c, p =>
    visit f a (p ++ [0]) && visit f b (p ++ [1]) && visit f c (p ++ [2])

theorem visit_spec (f : List State → Bool) (t : Trie) (p qs : List State)
    (ok : visit f t p = true) (h : mem t qs = true) : f (p ++ qs) = true := by
  induction t generalizing p qs with
  | empty => cases qs <;> simp [mem] at h
  | leaf =>
    cases qs with
    | nil => simpa [visit] using ok
    | cons => simp [mem] at h
  | node a b c ha hb hc =>
    simp only [visit, Bool.and_eq_true] at ok
    cases qs with
    | nil => simp [mem] at h
    | cons q qs =>
      have cases3 : ∀ i : State, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      rcases cases3 q with rfl | rfl | rfl
      · simpa using ha _ qs ok.1.1 h
      · simpa using hb _ qs ok.1.2 h
      · simpa using hc _ qs ok.2 h

/- The search builds a literal trie at elaboration time. The checks below
   are independent of how it was found, including the search depth. -/
private def insertStack : List State → Trie → Trie
  | [], _ => leaf
  | q :: qs, t =>
    let (a, b, c) := match t with
      | node a b c => (a, b, c)
      | _ => (empty, empty, empty)
    if q.val = 0 then node (insertStack qs a) b c
    else if q.val = 1 then node a (insertStack qs b) c
    else node a b (insertStack qs c)

private def discover : Trie := Id.run do
  let initial := List.replicate 10 (2 : State)
  let mut seen := insertStack initial empty
  let mut frontier := [initial]
  -- Every nonempty round accounts for a new stack in the finite state space.
  for _ in [:3^10] do
    if frontier.isEmpty then break
    let mut fresh := []
    for s in frontier do
      for bit in [0, 1] do
        let nextStack := move s bit
        unless mem seen nextStack do
          seen := insertStack nextStack seen
          fresh := nextStack :: fresh
    frontier := fresh
  return seen

private def quoteTrie : Trie → Lean.Expr
  | empty => Lean.mkConst ``Trie.empty
  | leaf => Lean.mkConst ``Trie.leaf
  | node a b c =>
    Lean.mkApp3 (Lean.mkConst ``Trie.node) (quoteTrie a) (quoteTrie b) (quoteTrie c)

elab "tenScanTrie" : term => return quoteTrie discover

private def cert : Trie := tenScanTrie

private theorem initial : mem cert (List.replicate 10 2) = true := by decide +kernel

private def closed (s : List State) : Bool := mem cert (move s 0) && mem cert (move s 1)

set_option maxHeartbeats 16000000 in
private theorem closure : visit closed cert [] = true := by decide +kernel

private def small (s : List State) : Bool := decide (stack 14247 s 0 < 4096)

set_option maxHeartbeats 16000000 in
private theorem tails : visit small cert [] = true := by decide +kernel

private theorem bound (n x : Nat) (s : List State) (hx : x < 2^n)
    (hs : mem cert s = true) : stack 14247 s x < 2^(n+12) := by
  induction n generalizing x s with
  | zero =>
    have h : x = 0 := by simpa using hx
    subst x
    have ok : decide (stack 14247 s 0 < 4096) = true := visit_spec small cert [] s tails hs
    exact of_decide_eq_true ok
  | succ n ih =>
    have both : mem cert (move s 0) = true ∧ mem cert (move s 1) = true :=
      Bool.and_eq_true _ _ |>.mp (visit_spec closed cert [] s closure hs)
    have lo : x%2 = 0 ∨ x%2 = 1 := by omega
    have h : mem cert (move s (x%2)) = true := by
      rcases lo with e|e
      · rw [e]; exact both.1
      · rw [e]; exact both.2
    rw [Nat.pow_succ] at hx
    have half : stack 14247 s x / 2 < 2^(n+12) := by
      rw [step]
      exact ih _ _ (by omega) h
    rw [show n+1+12 = n+12+1 by omega, Nat.pow_succ]
    omega

end Column

/-- A uniform bound over all finite inputs. The initial n cells may include padding. -/
theorem ten_bound (x n : Nat) (hx : x < 2^n) : iterG x 10 < 2^(n+12) := by
  rw [← Column.start]
  exact Column.bound n x _ hx Column.initial

end SmallMachine14247
