import Std

/-! # The two cycle words of each positive base-four length for machine 315

The two floor formulas give the prefixes of 212121… and 321212….
Extending either word appends 1 to an even prefix and 2 to an odd one.
-/

namespace SmallMachine315

def first (m : Nat) : Nat := 3 * 4^m / 5
def second (m : Nat) : Nat := 9 * 4^m / 10

-- Modulo 20 determines both remainders and the parities of both quotients.
private theorem residues (m : Nat) (hm : 0 < m) :
    ∃ q : Nat, 4^m = 20*q + 4 ∨ 4^m = 20*q + 16 := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      exact ⟨0, Or.inl rfl⟩
    rw [Nat.pow_succ]
    obtain ⟨q, hq | hq⟩ := ih (by omega)
    · exact ⟨4*q, Or.inr (by omega)⟩
    · exact ⟨4*q + 3, Or.inl (by omega)⟩

theorem first_succ (m : Nat) (hm : 0 < m) :
    first (m+1) = 4 * first m + 1 + first m % 2 := by
  unfold first
  rw [Nat.pow_succ]
  obtain ⟨q,hq⟩ := residues m hm
  omega

theorem second_succ (m : Nat) (hm : 0 < m) :
    second (m+1) = 4 * second m + 1 + second m % 2 := by
  unfold second
  rw [Nat.pow_succ]
  obtain ⟨q,hq⟩ := residues m hm
  omega

theorem opposite (m : Nat) (hm : 0 < m) :
    first m % 2 + second m % 2 = 1 := by
  unfold first second
  obtain ⟨q,hq⟩ := residues m hm
  omega

theorem bounds (m : Nat) (hm : 0 < m) :
    4^(m-1) ≤ first m ∧ first m < second m ∧ second m < 4^m := by
  cases m with
  | zero => omega
  | succ n =>
    unfold first second
    rw [Nat.pow_succ, Nat.succ_sub_one]
    have : 0 < 4^n := Nat.pow_pos (by decide)
    omega

theorem length_unique {x m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (hxm : 4^(m-1) ≤ x ∧ x < 4^m) (hxn : 4^(n-1) ≤ x ∧ x < 4^n) :
    m = n := by
  rcases Nat.lt_trichotomy m n with h | h | h
  · have : 4^m ≤ 4^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · exact h
  · have : 4^n ≤ 4^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

end SmallMachine315
