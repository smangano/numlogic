import Std

/-!
# Wires and clocks for the infinite Boolean machines

Wire zero is the low wire. A state has no allocated width. A finite input
extends a finite Boolean word by false wires forever. Naturals index wires
and ticks only. There is no function decoding a stream to an integer.
-/

namespace BooleanMachine

abbrev Bits := Nat → Bool
abbrev Machine := Bits → Bits

def push (b : Bool) (x : Bits) : Bits
  | 0 => b
  | i+1 => x i

def tail (x : Bits) : Bits := fun i => x (i+1)
def zeros : Bits := fun _ => false
def ones : Bits := fun _ => true

@[simp] theorem push_zero (b : Bool) (x : Bits) : push b x 0 = b := rfl
@[simp] theorem push_succ (b : Bool) (x : Bits) (i : Nat) :
    push b x (i+1) = x i := rfl
@[simp] theorem tail_push (b : Bool) (x : Bits) : tail (push b x) = x := rfl
@[simp] theorem push_tail (x : Bits) : push (x 0) (tail x) = x := by
  funext i
  cases i <;> rfl

def run (f : Machine) (x : Bits) : Nat → Bits
  | 0 => x
  | n+1 => run f (f x) n

@[simp] theorem run_zero (f : Machine) (x : Bits) : run f x 0 = x := rfl
@[simp] theorem run_succ (f : Machine) (x : Bits) (n : Nat) :
    run f x (n+1) = run f (f x) n := rfl

theorem run_succ_end (f : Machine) (x : Bits) (n : Nat) :
    run f x (n+1) = f (run f x n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

theorem run_add (f : Machine) (x : Bits) (m n : Nat) :
    run f x (m+n) = run f (run f x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, run_succ_end, ih, run_succ_end f (run f x m)]

def FiniteInput (x : Bits) : Prop := ∃ k, ∀ i, k ≤ i → x i = false
def Live (x : Bits) : Prop := ∃ i, x i = true

/-- Every fixed bank of low wires eventually has a lit wire above it
at every subsequent tick. The witness wire may move with time. -/
def Escapes (f : Machine) (x : Bits) : Prop :=
  ∀ k, ∃ t, ∀ s, t ≤ s → ∃ i, k ≤ i ∧ run f x s i = true

theorem FiniteInput.tail {x : Bits} (hx : FiniteInput x) :
    FiniteInput (BooleanMachine.tail x) := by
  obtain ⟨k, h⟩ := hx
  exact ⟨k, fun i hi => h (i+1) (Nat.le_succ_of_le hi)⟩

theorem FiniteInput.push {x : Bits} (hx : FiniteInput x) (b : Bool) :
    FiniteInput (BooleanMachine.push b x) := by
  obtain ⟨k, h⟩ := hx
  refine ⟨k+1, ?_⟩
  rintro (_|i) hi
  · exact absurd hi (Nat.not_succ_le_zero k)
  · exact h i (Nat.le_of_succ_le_succ hi)

theorem finite_zeros : FiniteInput zeros := ⟨0, fun _ _ => rfl⟩
theorem not_live_zeros : ¬ Live zeros := by
  rintro ⟨i, hi⟩
  cases hi

/-- The same state never occurs twice on a fresh trajectory. -/
def Fresh (f : Machine) (x : Bits) : Prop :=
  ∀ i j, run f x i = run f x j → i = j

/-- Escape without a numerical height function. Every individual state
can be avoided after its only visit. Induction on the low wires
combines two such cutoffs by splitting the next Boolean. -/
theorem Fresh.escapes {f : Machine} {x : Bits} (h : Fresh f x) : Escapes f x := by
  have avoid (k : Nat) (z : Bits) :
      ∃ t, ∀ s, t ≤ s → run tail (run f x s) k ≠ z := by
    induction k generalizing z with
    | zero =>
      by_cases hit : ∃ s, run f x s = z
      · obtain ⟨i,hi⟩ := hit
        exact ⟨i+1,fun s hs eq => Nat.ne_of_lt hs (h i s (hi.trans eq.symm))⟩
      · exact ⟨0,fun s _ eq => hit ⟨s,eq⟩⟩
    | succ k ih =>
      obtain ⟨a,ha⟩ := ih (push false z)
      obtain ⟨b,hb⟩ := ih (push true z)
      refine ⟨max a b, fun s hs eq => ?_⟩
      rw [run_succ_end] at eq
      have e := push_tail (run tail (run f x s) k)
      rw [eq] at e
      cases bit : run tail (run f x s) k 0 <;> rw [bit] at e
      · exact ha s (Nat.le_trans (Nat.le_max_left ..) hs) e.symm
      · exact hb s (Nat.le_trans (Nat.le_max_right ..) hs) e.symm
  intro k
  obtain ⟨t,ht⟩ := avoid k zeros
  refine ⟨t,fun s hs => ?_⟩
  apply Classical.byContradiction
  intro dark
  apply ht s hs
  funext i
  have shift (n : Nat) (y : Bits) : run tail y n i = y (i+n) := by
    induction n generalizing y with
    | zero => rfl
    | succ n ih => exact ih (tail y)
  rw [shift]
  exact Bool.eq_false_iff.mpr (fun h => dark ⟨_,Nat.le_add_left ..,h⟩)

/-- If each tick still has a false tail, a return would revisit one
fixed bank of wires arbitrarily late, contradicting escape. -/
theorem escapes_iff_fresh {f : Machine} {x : Bits}
    (finite : ∀ t, FiniteInput (run f x t)) : Escapes f x ↔ Fresh f x := by
  refine ⟨fun far => ?_, Fresh.escapes⟩
  have noReturn (i j : Nat) (lt : i < j) (eq : run f x i = run f x j) : False := by
    obtain ⟨k,hk⟩ := finite i
    obtain ⟨t,ht⟩ := far k
    have late (d : Nat) : ∃ s, d ≤ s ∧ run f x s = run f x i := by
      induction d with
      | zero => exact ⟨i,Nat.zero_le _,rfl⟩
      | succ d ih =>
        obtain ⟨s,hs,e⟩ := ih
        obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
        rw [run_add] at eq
        exact ⟨s+p, by omega, by rw [run_add,e,← eq]⟩
    obtain ⟨s,hs,e⟩ := late t
    obtain ⟨u,hu,onwire⟩ := ht s hs
    rw [e,hk u hu] at onwire
    contradiction
  intro i j e
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun h => noReturn j i h e.symm))
    (Nat.le_of_not_gt (fun h => noReturn i j h e))

end BooleanMachine
