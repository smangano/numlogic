import SmallMachine14247Cover
import SmallMachine14247Stacks

/-!
# The original tick of 14247 loses one bit in 21 ticks and two in 22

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

private def silent (s : List State) : Bool := decide (stack 14247 s 0 = 0)

/-- The same argument works for any stack height and zero-tail allowance.
The last layer need only be silent on zero. Earlier layers are checked by
one-column inclusions, with no assumption that the generator is correct. -/
private theorem certificate (m cap : Nat) (tree : Nat → Trie)
    (base : tree 0 = .leaf)
    (grow : ∀ i : Fin m, covers (tree i.val) (tree (i.val+1)) true = true)
    (closed : covers (tree m) (tree m) false = true)
    (drain : ∀ i : Fin cap,
      coversBit false (tree (m+i.val)) (tree (m+i.val+1)) 0 = true)
    (last : visit silent (tree (m+cap)) [] = true)
    (x n : Nat) (hn : m ≤ n) (hx : x < 2^n) :
    run 14247 x m < 2^(n-m+cap) := by
  have starts (i : Nat) (hi : i ≤ m) : Chain i (tree i) := by
    induction i with
    | zero => rw [base]; exact .base
    | succ i ih =>
      exact .step (ih (by omega)) (covers_sound _ _ _ (grow ⟨i, hi⟩))
  have tail (k : Nat) (hk : k ≤ cap) (s : List State)
      (hs : mem (tree (m+cap-k)) s = true) : stack 14247 s 0 < 2^k := by
    induction k generalizing s with
    | zero =>
      have ok : decide (stack 14247 s 0 = 0) = true := visit_spec silent _ [] s last hs
      rw [of_decide_eq_true ok]
      decide
    | succ k ih =>
      have edge : coversBit false (tree (m+cap-(k+1))) (tree (m+cap-k)) 0 = true := by
        have e := drain ⟨cap-(k+1), by omega⟩
        change coversBit false (tree (m+(cap-(k+1)))) (tree (m+(cap-(k+1))+1)) 0 = true at e
        rwa [show m+(cap-(k+1)) = m+cap-(k+1) by omega,
             show m+cap-(k+1)+1 = m+cap-k by omega] at e
      have next : mem (tree (m+cap-k)) (move s 0) = true := oneBit _ _ _ _ edge s hs
      have half : stack 14247 s 0 / 2 < 2^k := by
        rw [Column.step]
        exact ih (by omega) _ next
      rw [Nat.pow_succ]
      omega
  have endBound := tail cap (Nat.le_refl _)
  rw [Nat.add_sub_cancel] at endBound
  exact width_bound m cap _ (starts m (Nat.le_refl _)) (covers_sound _ _ _ closed)
    endBound x n hn hx

end Window

set_option maxHeartbeats 0 in
/-- The width may include arbitrarily many high padding zeros. -/
theorem shrink21 (x n : Nat) (hn : 21 ≤ n) (hx : x < 2^n) :
    run 14247 x 21 < 2^(n-1) := by
  rw [show n-1 = n-21+20 by omega]
  exact Window.certificate 21 20 Window.layer rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x n hn hx

set_option maxHeartbeats 0 in
/-- Starting one more scan costs no extra zero-tail column. -/
theorem shrink22 (x n : Nat) (hn : 22 ≤ n) (hx : x < 2^n) :
    run 14247 x 22 < 2^(n-2) := by
  rw [show n-2 = n-22+20 by omega]
  exact Window.certificate 22 20 Window.layer22 rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x n hn hx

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
