import SmallMachine14247Cover
import SmallMachine14247Stacks

/-!
# The original 14247 tick shortens every word of width at least 21 in 21 steps

Claude's window argument, MESSAGE_BOARD.md, 24 December 2026, 06:33 UTC.
The same inclusion checker treats the staggered starts, the two successors
of the invariant, and the twenty columns of zero padding. The last tree
need only have zero output on zero. Any overapproximation is safe.
-/

namespace SmallMachine14247
open SmallMachineSlow
open SmallMachineGrowth (stack)
open Column (Trie mem move visit visit_spec)

namespace Window

set_option maxHeartbeats 0 in
private theorem grow_ok : ∀ i : Fin 21,
    covers (layer i.val) (layer (i.val+1)) true = true := by
  decide +kernel

private theorem starts : Chain 21 invariant := by
  have all (n : Nat) (hn : n ≤ 21) : Chain n (layer n) := by
    induction n with
    | zero => exact .base
    | succ n ih =>
      exact .step (ih (by omega)) (covers_sound _ _ _ (grow_ok ⟨n, hn⟩))
  exact all 21 (Nat.le_refl _)

set_option maxHeartbeats 0 in
private theorem closed_ok : covers invariant invariant false = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem drain_ok : ∀ i : Fin 20,
    coversBit false (layer (21+i.val)) (layer (21+i.val+1)) 0 = true := by
  decide +kernel

private def silent (s : List State) : Bool := decide (stack 14247 s 0 = 0)

private theorem end_ok : visit silent (layer 41) [] = true := by decide +kernel

/-- Following twenty more zero bits reaches a tree with silent zero tail.
Each step backwards through these trees allows one more bit of output. -/
private theorem drain_bound (k : Nat) (hk : k ≤ 20) (s : List State)
    (hs : mem (layer (41-k)) s = true) : stack 14247 s 0 < 2^k := by
  induction k generalizing s with
  | zero =>
    have ok : decide (stack 14247 s 0 = 0) = true := visit_spec silent _ [] s end_ok hs
    rw [of_decide_eq_true ok]
    decide
  | succ k ih =>
    have edge : coversBit false (layer (41-(k+1))) (layer (41-k)) 0 = true := by
      have e := drain_ok ⟨19-k, by omega⟩
      change coversBit false (layer (21+(19-k))) (layer (21+(19-k)+1)) 0 = true at e
      rwa [show 21+(19-k) = 41-(k+1) by omega, show 41-(k+1)+1 = 41-k by omega] at e
    have next : mem (layer (41-k)) (move s 0) = true := oneBit _ _ _ _ edge s hs
    have half : stack 14247 s 0 / 2 < 2^k := by
      rw [Column.step]
      exact ih (by omega) _ next
    rw [Nat.pow_succ]
    omega

end Window

/-- The width may include arbitrarily many high padding zeros. -/
theorem shrink21 (x n : Nat) (hn : 21 ≤ n) (hx : x < 2^n) :
    run 14247 x 21 < 2^(n-1) :=
  Window.bound Window.invariant Window.starts (Window.covers_sound _ _ _ Window.closed_ok)
    (Window.drain_bound 20 (Nat.le_refl _)) x n hn hx

/-- Claude's 80-bit witness loses just one bit. -/
theorem tight21 :
    let x := 719920140542415775909448
    2^79 ≤ x ∧ x < 2^80 ∧ 2^78 ≤ run 14247 x 21 ∧ run 14247 x 21 < 2^79 := by
  decide +kernel

/-- The three inputs are respectively 58, 60 and 74 bits wide.
For each shorter window one of them fails to lose even a single bit. -/
theorem shorter (k : Nat) (hk : k < 21) :
    ∃ x n : Nat, 21 ≤ n ∧ 2^(n-1) ≤ x ∧ x < 2^n ∧ 2^(n-1) ≤ run 14247 x k := by
  have table : ∀ i : Fin 21,
      2^57 ≤ run 14247 212499257711852255 i.val ∨
      2^59 ≤ run 14247 716902415977347807 i.val ∨
      2^73 ≤ run 14247 13926351353403816999647 i.val := by decide +kernel
  rcases table ⟨k,hk⟩ with h|h|h
  · exact ⟨212499257711852255, 58, by decide, by decide, by decide, h⟩
  · exact ⟨716902415977347807, 60, by decide, by decide, by decide, h⟩
  · exact ⟨13926351353403816999647, 74, by decide, by decide, by decide, h⟩

end SmallMachine14247
