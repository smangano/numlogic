import BooleanBlocks
import BooleanTraceMemory
import BooleanIncrement

/-!
# Two ways to extend a Boolean word

Insert false-true pairs just above a true low wire, or extend a solid
run of true wires. The first change gives an identity of machines on
*every* high suffix. For the second, even the all-false suffix leaves
an unbounded family of distinct residual states.
-/

namespace BooleanMachine

/-- Connect the separately proved incrementer to the full-adder circuit. -/
theorem notebook_increment (x : Bits) : ripple false x one = increment x := by
  rw [add_one_wire]
  have scan (i : Nat) (b : Bool) (y : Bits) :
      ripple b y zeros i = (if b then increment y else y) i := by
    induction i generalizing b y with
    | zero => cases b <;> simp [ripple,zeros]
    | succ i ih =>
      rw [ripple, show tail zeros = zeros from rfl, ih]
      change (if carryGate (y 0) false b then increment (tail y) else tail y) i =
        tail (if b then increment y else y) i
      cases b <;> simp [carryGate,tail_increment]
  funext i
  exact scan i true x

/-- Low to high, the new word begins T (F T)^n followed by the old suffix. -/
def alternatingTip : Nat → Bits → Bits
  | 0, x => push true x
  | n+1, x => push true (push false (alternatingTip n x))

theorem finite_alternatingTip {x : Bits} (hf : FiniteInput x) (n : Nat) :
    FiniteInput (alternatingTip n x) := by
  induction n with
  | zero => exact hf.push _
  | succ n ih => exact (ih.push _).push _

/-- Feeding false and then true to the double carry emits two false
wires and restores the very same carry. -/
theorem cancel_pair (x : Bits) :
    mul .c2 (push false (push true x)) = push false (push false (mul .c2 x)) := by
  rw [mul_push, mul_push]
  rfl

theorem erase_pair (n : Nat) (x : Bits) :
    run collatz (alternatingTip (n+1) x) 3 = collatz (alternatingTip n x) := by
  have step (y : Bits) :
      run collatz (push true (push false (push true y))) 3 = collatz (push true y) := by
    rw [run_succ,collatz_true,cancel_pair]
    rfl
  cases n <;> exact step _

/-- Two extra ticks erase each inserted pair, with no condition at all
on the unread suffix. The equality holds for every subsequent tick. -/
theorem erase_pairs (n : Nat) (x : Bits) (t : Nat) :
    run collatz (alternatingTip n x) (2*n+1+t) =
    run collatz (push true x) (1+t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+1+t = 3+(2*n+t) by omega, run_add, erase_pair,
      ← run_succ, show 2*n+t+1 = 2*n+1+t by omega]
    exact ih

theorem hits_after (x : Bits) (d : Nat) :
    HitsOne (run collatz x d) ↔ HitsOne x := by
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨d+s,by rw [run_add,hs]⟩
  · intro hit
    obtain ⟨t,h⟩ := (hitsOne_iff_eventually_alternates x).mp hit
    apply (hitsOne_iff_eventually_alternates _).mpr
    refine ⟨t,fun i hi => ?_⟩
    rw [parity_run,parity_run,← Nat.add_assoc]
    exact h _ (Nat.le_trans hi (Nat.le_add_left ..))

/-- Extending the input this way preserves entry in both directions. -/
theorem alternating_extension_iff (n : Nat) (x : Bits) :
    HitsOne (alternatingTip n x) ↔ HitsOne (push true x) := by
  rw [← hits_after (alternatingTip n x) (2*n+1), ← hits_after (push true x) 1,
    erase_pairs n x 0]

/-- A nontrivial infinite family. The all-false high suffix leads to
the two-wire cycle by an explicitly indexed tick. -/
theorem alternating_lands (n : Nat) :
    run collatz (alternatingTip n zeros) (2*n+1) = two := by
  rw [erase_pairs n zeros 0]
  exact collatz_one

/-- For solid runs the states left after consuming the input escape
through higher wires as we increase the run length. The seed varies.
This does not prove escape of any individual Collatz orbit. -/
theorem solid_residuals_grow :
    ∀ k, ∃ t, ∀ n, t ≤ n → ∃ i, k ≤ i ∧ run collatz (truePrefix n zeros) n i = true := by
  have fresh : Fresh (mul .c2) zeros := fun _ _ eq => residual_injective eq
  simp only [run_truePrefix]
  exact fresh.escapes

/-- Every fixed observation deadline permits a finite, live input
that triggers the five-wire alarm at every inspected tick. -/
theorem no_fixed_alarm_cutoff (t : Nat) :
    ∃ x, FiniteInput x ∧ Live x ∧ ∀ i, i ≤ t → alarm x i = true := by
  obtain ⟨x,hf,⟨head,_⟩,⟨obs,_⟩⟩ := ones_shadow (t+5)
  refine ⟨x,hf,⟨0,head 0 (by omega)⟩,fun i hi => ?_⟩
  unfold alarm
  rw [obs i (by omega), obs (i+1) (by omega), obs (i+2) (by omega),
      obs (i+3) (by omega), obs (i+4) (by omega)]
  rfl

end BooleanMachine
