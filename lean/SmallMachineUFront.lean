import SmallMachineUCell

/-!
# Clearing alternate wires in the five-state machine

Keep the original top wire as a reference, moving its index down one
place at each tick. Among the wires at or below the reference, either
all are dark or the highest lit one is an even distance below it.
That prevents any wire an odd distance above the reference from lighting.
When the reference reaches wire zero the whole word has only even wires.
-/

namespace SmallMachineU
open SmallMachineRegular

/-- If the reference wire is dark, its neighbour below it must be dark
as well, and the same condition holds two wires lower. -/
def Guard (x : Nat) : Nat → Prop
  | 0 => True
  | n+1 => x.testBit (n+1) = true ∨ (x.testBit n = false ∧ Guard x (n-1))

def Clear (x n : Nat) : Prop :=
  ∀ j, x.testBit (n+1+2*j) = false

variable {x n : Nat}

theorem lit_guard (h : x.testBit n = true) : Guard x n := by
  cases n with
  | zero => rw [Guard]; trivial
  | succ n => rw [Guard]; exact Or.inl h

/-- A dark wire just above a guarded part cannot light from below. -/
theorem blocked (g : Guard x n) (off : x.testBit (n+1) = false) :
    (U x).testBit n = false := by
  rcases Nat.mod_two_eq_zero_or_one x with e|o
  · rw [even_U e, ← Nat.testBit_succ, off]
  cases n with
  | zero => rw [odd_low o,off]
  | succ n =>
    rw [odd_cell o,off]
    rw [Guard] at g
    rcases g with lit | ⟨dark,_⟩
    · simp [lit]
    · simp [dark]

private theorem pair (g : Guard x (n+2)) (h : (U x).testBit (n+1) = false) :
    x.testBit (n+1) = false ∧ Guard x n := by
  rw [Guard] at g
  rcases g with lit | lower
  · rcases Nat.mod_two_eq_zero_or_one x with e|o
    · rw [even_U e,← Nat.testBit_succ,lit] at h
      contradiction
    rw [odd_cell o,lit] at h
    cases a : x.testBit n <;> cases b : x.testBit (n+1) <;> simp [a,b] at h
    exact ⟨rfl,lit_guard a⟩
  · simpa using lower

theorem guard_step (n : Nat) (g : Guard x (n+1)) : Guard (U x) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [Guard]; trivial
    | succ n =>
      rw [Guard]
      cases dark : (U x).testBit (n+1)
      · obtain ⟨off,lower⟩ := pair g dark
        refine Or.inr ⟨blocked lower off,?_⟩
        cases n with
        | zero => change Guard (U x) 0; rw [Guard]; trivial
        | succ n => exact ih n (by omega) lower
      · exact Or.inl rfl

theorem clear_step (g : Guard x (n+1)) (c : Clear x (n+1)) : Clear (U x) n := by
  intro j
  cases j with
  | zero => exact blocked g (c 0)
  | succ j =>
    let i := n+2+2*j
    have prev : x.testBit i = false := c j
    have above : x.testBit (i+2) = false := by
      rw [show i+2 = n+1+1+2*(j+1) by unfold i; omega]
      exact c (j+1)
    rw [show n+1+2*(j+1) = i+1 by unfold i; omega]
    rcases Nat.mod_two_eq_zero_or_one x with e|o
    · rw [even_U e, ← Nat.testBit_succ, above]
    · rw [odd_cell o i,above,prev]; rfl

theorem guard_run (n x : Nat) (g : Guard x n) (c : Clear x n) :
    Clear (orbit x n) 0 := by
  induction n generalizing x with
  | zero => exact c
  | succ n ih =>
    rw [Nat.add_comm,orbit_add]
    exact ih (U x) (guard_step n g) (clear_step g c)

theorem top (x n : Nat) (e : width x = n+1) :
    x.testBit n = true ∧ ∀ i, n < i → x.testBit i = false := by
  induction n generalizing x with
  | zero =>
    have p : 0 < x := width_pos.mp (by omega)
    have eq := (width_one p).mp e
    subst x
    have : (1 : Nat) = 2^0 := by decide
    rw [this]
    constructor
    · decide
    intro i hi
    rw [Nat.testBit_two_pow,decide_eq_false (by omega)]
  | succ n ih =>
    rw [width] at e
    split at e
    · omega
    obtain ⟨a,b⟩ := ih (x/2) (by omega)
    refine ⟨by rw [Nat.testBit_succ,a],?_⟩
    intro i hi
    cases i with
    | zero => omega
    | succ i => rw [Nat.testBit_succ,b _ (by omega)]

/-- This holds exactly when the original top wire reaches position zero,
independent of which earlier ticks were odd. -/
theorem alternating (x n : Nat) (e : width x = n+1) :
    ∀ j : Nat, (orbit x n).testBit (2*j+1) = false := by
  obtain ⟨a,b⟩ := top x n e
  have c := guard_run n x (lit_guard a) (fun j => b _ (by omega))
  intro j
  rw [Nat.add_comm]
  exact c j

end SmallMachineU
