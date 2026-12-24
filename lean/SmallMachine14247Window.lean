import SmallMachine14247Growth
import SmallMachine14247Boundary

/-!
# From a finite set of columns to a uniform width bound for 14247

There are two phases. While building the stack, each input bit activates
one more tick and its lowest output bit is deleted. Once all ticks are
active, each further input bit updates the existing states and can emit
one output bit. An upper bound on the zero-tail emissions of all reachable
stacks now controls the output width for arbitrarily long inputs.
-/

namespace SmallMachine14247.Window
open SmallMachineSlow
open SmallMachineGrowth (stack start start_eq)
open Column (Trie mem move)

/-- With `grow = true` the next column also starts a new scan. -/
def Covers (a b : Trie) (grow : Bool) : Prop :=
  ∀ qs : List State, mem a qs = true → ∀ bit : Bit,
    mem b (if grow then extend qs bit else move qs bit.val) = true

/-- A cover for the initial triangular part, one column per tick. -/
inductive Chain : Nat → Trie → Prop where
  | base : Chain 0 .leaf
  | step {n : Nat} {a b : Trie} : Chain n a → Covers a b true → Chain (n+1) b

theorem Chain.contains {k : Nat} {cert : Trie} (h : Chain k cert) (x : Nat) :
    mem cert (start 14247 x k) = true := by
  induction h with
  | base => rfl
  | step _ covers ih =>
    rw [start_succ]
    exact covers _ ih _

/-- Each additional bit beyond the initial triangle contributes at most
one output bit on top of the uniform zero-tail allowance. -/
theorem stack_bound (cert : Trie) (closed : Covers cert cert false) (cap : Nat)
    (tail : ∀ qs : List State, mem cert qs = true → stack 14247 qs 0 < 2^cap)
    (qs : List State) (hs : mem cert qs = true) (x n : Nat) (hx : x < 2^n) :
    stack 14247 qs x < 2^(n+cap) := by
  induction n generalizing qs x with
  | zero =>
    have h : x = 0 := by simpa using hx
    rw [h, Nat.zero_add]
    exact tail qs hs
  | succ n ih =>
    have next : mem cert (move qs (x%2)) = true := closed qs hs (low x)
    rw [Nat.pow_succ] at hx
    have half : stack 14247 qs x / 2 < 2^(n+cap) := by
      rw [Column.step]
      exact ih _ next _ (by omega)
    rw [show n+1+cap = n+cap+1 by omega, Nat.pow_succ]
    omega

theorem width_bound (k cap : Nat) (cert : Trie) (starts : Chain k cert)
    (closed : Covers cert cert false)
    (tail : ∀ qs : List State, mem cert qs = true → stack 14247 qs 0 < 2^cap)
    (x n : Nat) (hn : k ≤ n) (hx : x < 2^n) :
    run 14247 x k < 2^(n-k+cap) := by
  have initial : run 14247 x k = stack 14247 (start 14247 x k) (x/2^k) := by
    simpa only [Nat.mul_zero, Nat.add_zero] using start_eq flushes x 0 k
  rw [initial]
  apply stack_bound cert closed cap tail _ (starts.contains x)
  apply Nat.div_lt_of_lt_mul
  rwa [← Nat.pow_add, Nat.add_sub_of_le hn]

/-- Losing at least one bit in 21 ticks for every input width at least 21. -/
theorem bound (cert : Trie) (starts : Chain 21 cert) (closed : Covers cert cert false)
    (tail : ∀ qs : List State, mem cert qs = true → stack 14247 qs 0 < 2^20)
    (x n : Nat) (hn : 21 ≤ n) (hx : x < 2^n) :
    run 14247 x 21 < 2^(n-1) := by
  rw [show n-1 = n-21+20 by omega]
  exact width_bound 21 20 cert starts closed tail x n hn hx

end SmallMachine14247.Window
