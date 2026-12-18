import SmallMachineU

/-!
# Finite parity records of the alternative five-state rule

The next unread bit enters each scan by a permutation. Hence the first
n orbit parities determine exactly the low n seed bits. Every finite
record occurs on positive seeds, including seeds beyond any fixed bound.
-/

namespace SmallMachineU
open SmallMachineSlow SmallMachineFiveArithmetic

/-- Chronological order, true for an odd tick. -/
def trace (x : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => trace x n ++ [decide (orbit x n % 2 = 1)]

theorem trace_succ (x n : Nat) :
    trace x (n+1) = trace x n ++ [decide (orbit x n % 2 = 1)] := rfl

theorem trace_cons (x n : Nat) :
    trace x (n+1) = decide (x%2 = 1) :: trace (U x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trace_succ, ih, trace_succ (U x), Nat.add_comm n 1, orbit_add]
    rfl

private theorem split_mod (x y n : Nat) :
    x % 2^(n+1) = y % 2^(n+1) ↔
      x % 2 = y % 2 ∧ x/2 % 2^n = y/2 % 2^n := by
  rw [Nat.pow_succ']
  have dvd : 2 ∣ 2 * 2^n := Nat.dvd_mul_right _ _
  rw [← Nat.mod_mod_of_dvd x dvd, ← Nat.mod_mod_of_dvd y dvd,
    ← Nat.mod_mul_right_div_self x, ← Nat.mod_mul_right_div_self y]
  omega

private theorem scan_mod (q : State) (x y n : Nat) :
    value true q x % 2^n = value true q y % 2^n ↔ x % 2^n = y % 2^n := by
  induction n generalizing q x y with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    have scan (z : Nat) := arithmetic true q (low z) (z/2)
    have eq (z : Nat) : 2*(z/2)+(low z).val = z := by
      unfold low; simp; omega
    have lo (z : Nat) : value true q z % 2 = emit q (low z) := by
      have a := scan z
      rw [eq] at a
      have h : emit q (low z) < 2 := Nat.mod_lt _ (by decide)
      omega
    have hi (z : Nat) : value true q z / 2 = value true (dest true q (low z)) (z/2) := by
      have a := scan z
      rw [eq] at a
      have h : emit q (low z) < 2 := Nat.mod_lt _ (by decide)
      omega
    have bit : emit q (low x) = emit q (low y) ↔ x%2 = y%2 := by
      change (q.val+x%2)%2 = (q.val+y%2)%2 ↔ x%2 = y%2
      omega
    rw [split_mod, split_mod x y, lo, lo, bit, hi, hi]
    by_cases e : x%2 = y%2
    · have l : low x = low y := Fin.ext e
      rw [l,ih]
    · simp [e]

/-- Every possible continuation is determined up to its current precision. -/
theorem trace_iff (x y n : Nat) :
    trace x n = trace y n ↔ x % 2^n = y % 2^n := by
  induction n generalizing x y with
  | zero => simp [trace,Nat.mod_one]
  | succ n ih =>
    have bit : decide (x%2 = 1) = decide (y%2 = 1) ↔ x%2 = y%2 := by
      simp; omega
    rw [trace_cons,trace_cons,List.cons.injEq,bit,ih,split_mod]
    by_cases e : x%2 = y%2
    · unfold U rule
      by_cases h : x%2 = 0
      · rw [if_pos h, if_pos (e.symm.trans h)]
      · rw [if_neg h,if_neg (by omega),scan_mod]
    · simp [e]

/-- For a prescribed prefix, the two candidate lifts have opposite next readings. -/
theorem trace_representative (w : List Bool) :
    ∃ x < 2^w.length, trace x w.length = w := by
  suffices ∀ v : List Bool, ∃ x < 2^v.reverse.length, trace x v.reverse.length = v.reverse by
    simpa using this w.reverse
  intro v
  induction v with
  | nil => exact ⟨0, by decide, rfl⟩
  | cons b v ih =>
    obtain ⟨x, small, prev⟩ := ih
    rw [List.reverse_cons,List.length_append,List.length_singleton]
    let n := v.reverse.length
    change x < 2^n at small
    have first : trace (x+2^n) n = trace x n := (trace_iff _ _ _).mpr (Nat.add_mod_right _ _)
    have tall : x + 2^n < 2^(n+1) := by rw [Nat.pow_succ]; omega
    have ne : trace (x+2^n) (n+1) ≠ trace x (n+1) := by
      rw [Ne,trace_iff,Nat.mod_eq_of_lt tall,Nat.mod_eq_of_lt (show x < 2^(n+1) by omega)]
      omega
    rw [trace_succ,trace_succ x,first] at ne
    by_cases e : decide (orbit x n % 2 = 1) = b
    · refine ⟨x, by change x < 2^(n+1); omega, ?_⟩
      rw [trace_succ,prev,e]
    · have other : decide (orbit (x+2^n) n % 2 = 1) = b := by
        have uniqueBit : ∀ i j v : Bool, i ≠ v → j ≠ i → j = v := by decide
        apply uniqueBit _ _ _ e
        intro eq
        exact ne (by rw [eq])
      exact ⟨x + 2^n, tall, by rw [trace_succ,first,prev,other]⟩

theorem trace_realize_small (w : List Bool) :
    ∃ x : Nat, 1 < x ∧ x < 2^(w.length+2) ∧ trace x w.length = w := by
  obtain ⟨x,small,h⟩ := trace_representative w
  refine ⟨x+2^w.length*2, by omega, by rw [Nat.pow_add]; omega, ?_⟩
  exact ((trace_iff _ _ _).mpr (Nat.add_mul_mod_self_left _ _ _)).trans h

theorem trace_realize (w : List Bool) :
    ∃ x : Nat, 1 < x ∧ trace x w.length = w := by
  obtain ⟨x,lo,_,ok⟩ := trace_realize_small w
  exact ⟨x,lo,ok⟩

end SmallMachineU
