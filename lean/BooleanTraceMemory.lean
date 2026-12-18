import BooleanParity

/-!
# Memory needed to emit the parity trace

Read one input wire per tick, starting at wire zero, and emit the
parity observation for that tick. Even on inputs consisting of a
nonempty run of true wires followed by false forever, every run
length requires a different state before reading the first false.
-/

namespace BooleanMachine

def truePrefix : Nat → Bits → Bits
  | 0, x => x
  | n+1, x => push true (truePrefix n x)

theorem truePrefix_finite (n : Nat) : FiniteInput (truePrefix n zeros) := by
  induction n with
  | zero => exact finite_zeros
  | succ n ih => exact ih.push true

private theorem mul_truePrefix (n : Nat) (x : Bits) :
    mul .c2 (truePrefix n x) = truePrefix n (mul .c2 x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [truePrefix, mul_push, truePrefix, ← ih]
    rfl

/-- Consuming a true wire leaves one extra copy of the same carry
machine acting on the entire unread tail. -/
theorem run_truePrefix (n : Nat) (x : Bits) :
    run collatz (truePrefix n x) n = run (mul .c2) x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [truePrefix, run_succ, collatz_true, mul_truePrefix, ih]
    rfl

theorem mul_injective (c : Carry) : Function.Injective (mul c) := by
  intro x y eq
  funext i
  exact (sameLow_mul_iff (i+1) c x y).mp (by rw [eq]; intro _ _; rfl)
    i (Nat.lt_succ_self _)

private theorem never_clear (n : Nat) : run (mul .c2) zeros (n+1) ≠ zeros := by
  have finite (i : Nat) : FiniteInput (run (mul .c2) zeros i) := by
    induction i with
    | zero => exact finite_zeros
    | succ i ih => rw [run_succ_end]; exact ih.mul _
  rw [run_succ_end]
  intro clear
  have h := live_mul (finite n) (c := .c2) (by decide)
  rw [clear] at h
  exact not_live_zeros h

theorem residual_injective : Function.Injective (run (mul .c2) zeros) := by
  intro m n eq
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact absurd eq.symm (never_clear n)
  | succ m ih =>
    cases n with
    | zero => exact absurd eq (never_clear m)
    | succ n =>
      rw [run_succ_end, run_succ_end _ _ n] at eq
      exact congrArg Nat.succ (ih (mul_injective _ eq))

/-- Once the input has gone dark, the remaining output traces still
distinguish every length of the preceding run. -/
theorem remaining_trace_injective :
    Function.Injective (fun n i => parity (truePrefix n zeros) (n+i)) := by
  intro m n eq
  apply residual_injective
  apply parity_injective
  funext i
  rw [← run_truePrefix, ← run_truePrefix n, parity_run, parity_run]
  exact congrFun eq i

/-- A deterministic synchronous transducer. Every tick reads one wire,
emits one Boolean and updates the state by the same rule. -/
structure Encoder (State : Type) where
  tick : State → Bool → Bool × State

namespace Encoder

variable {State : Type} (e : Encoder State)

def output (s : State) (x : Bits) : Bits
  | 0 => (e.tick s (x 0)).1
  | i+1 => output (e.tick s (x 0)).2 (tail x) i

def afterTrue (s : State) : Nat → State
  | 0 => s
  | n+1 => afterTrue (e.tick s true).2 n

theorem output_truePrefix (s : State) (x : Bits) (n i : Nat) :
    e.output s (truePrefix n x) (n+i) = e.output (e.afterTrue s n) x i := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add]; exact ih _

/-- No finite state set suffices, even restricted to positive-length
true runs. A state must encode the run length before seeing the rest. -/
theorem unbounded_memory (s : State)
    (correct : ∀ n, e.output s (truePrefix (n+1) zeros) = parity (truePrefix (n+1) zeros)) :
    Function.Injective (fun n => e.afterTrue s (n+1)) := by
  intro m n eq
  change e.afterTrue s (m+1) = e.afterTrue s (n+1) at eq
  apply Nat.succ.inj
  apply remaining_trace_injective
  funext i
  change parity (truePrefix (m+1) zeros) (m+1+i) = parity (truePrefix (n+1) zeros) (n+1+i)
  rw [← correct, ← correct n, output_truePrefix, output_truePrefix, eq]

theorem unbounded_memory_of_finite_inputs (s : State)
    (correct : ∀ x, FiniteInput x → Live x → e.output s x = parity x) :
    ∃ f : Nat → State, Function.Injective f :=
  ⟨_, e.unbounded_memory s (fun n => correct _ (truePrefix_finite (n+1)) ⟨0, rfl⟩)⟩

end Encoder
end BooleanMachine
