import CollatzRunDescent

/-!
# Controlling a family of clocks using two representatives

Every clock advances by zero or one per tick. Changing their order forces
two clocks to have shown the same value at some tick. The consequences of
such a contact are hypotheses. In particular, equal odd counts alone do
not imply a meeting of Collatz endpoints.
-/

namespace CollatzClockStrip

variable {ι : Type} {c : ι → Nat → Nat} {lo hi : ι} {T : Nat}

/-- The tick following time `t < T` advances the clock by zero or one. -/
def UnitTicks (c : ι → Nat → Nat) (T : Nat) : Prop :=
  ∀ i t, t < T → c i t ≤ c i (t+1) ∧ c i (t+1) ≤ c i t + 1

/-- Equality at any time from zero through the horizon, inclusive. -/
def Touches (c : ι → Nat → Nat) (T : Nat) (i j : ι) : Prop :=
  ∃ t ≤ T, c i t = c j t

theorem crossing (ticks : UnitTicks c T) {i j : ι}
    (initial : c i 0 ≤ c j 0) (terminal : c j T ≤ c i T) :
    Touches c T i j := by
  induction T with
  | zero => exact ⟨0, Nat.le_refl _, Nat.le_antisymm initial terminal⟩
  | succ t ih =>
    by_cases before : c j t ≤ c i t
    · obtain ⟨u, hu, same⟩ := ih (fun k r hr => ticks k r (by omega)) before
      exact ⟨u, by omega, same⟩
    · have left := (ticks i t (by omega)).2
      have right := (ticks j t (by omega)).1
      exact ⟨t+1, Nat.le_refl _, by omega⟩

/-- All final readings lie between the two final representatives with
allowance `d` on either side. Even if the representatives cross, the
two separate inequalities still hold. -/
theorem strip (ticks : UnitTicks c T) (d : Nat)
    (initial : ∀ i, c lo 0 ≤ c i 0 ∧ c i 0 ≤ c hi 0)
    (close : ∀ i r, r = lo ∨ r = hi → Touches c T i r →
      c i T ≤ c r T + d ∧ c r T ≤ c i T + d) (i : ι) :
    c lo T ≤ c i T + d ∧ c i T ≤ c hi T + d := by
  constructor
  · by_cases below : c i T ≤ c lo T
    · obtain ⟨t, ht, eq⟩ := crossing ticks (initial i).1 below
      exact (close i lo (.inl rfl) ⟨t, ht, eq.symm⟩).2
    · omega
  · by_cases above : c hi T ≤ c i T
    · exact (close i hi (.inr rfl) (crossing ticks (initial i).2 above)).1
    · omega

/-- If the representatives end together, every clock must have touched
at least one of them. The stamps may encode any extra terminal data. -/
theorem stamps_eq {α : Type} (stamp : ι → α) (ticks : UnitTicks c T)
    (initial : ∀ i, c lo 0 ≤ c i 0 ∧ c i 0 ≤ c hi 0)
    (finalEq : c lo T = c hi T)
    (agree : ∀ i r, r = lo ∨ r = hi → Touches c T i r → stamp i = stamp r)
    (i j : ι) : stamp i = stamp j := by
  have common (x : ι) : stamp x = stamp lo := by
    by_cases below : c x T ≤ c lo T
    · obtain ⟨t, ht, eq⟩ := crossing ticks (initial x).1 below
      exact agree x lo (.inl rfl) ⟨t, ht, eq.symm⟩
    · have hit := crossing ticks (initial x).2 (by omega)
      exact (agree x hi (.inr rfl) hit).trans
        (agree hi lo (.inl rfl) ⟨T, Nat.le_refl _, finalEq.symm⟩)
  exact (common i).trans (common j).symm

open CollatzDescent CollatzRunDescent

/-- On an aligned block, start observing the odd counts after the first
`s` shortcuts. Keep those initial counts in the clock readings. -/
def blockClock (q s : Nat) (i : Fin (2^s)) (t : Nat) : Nat :=
  oddCount (2^s*q + i.val) (s+t)

def first (s : Nat) : Fin (2^s) := ⟨0, Nat.two_pow_pos s⟩

def last (s : Nat) : Fin (2^s) :=
  ⟨2^s - 1, by have := Nat.two_pow_pos s; omega⟩

theorem block_ticks (q s T : Nat) : UnitTicks (blockClock q s) T := by
  intro i t _
  unfold blockClock
  rw [← Nat.add_assoc, oddCount_add_steps _ (s+t) 1]
  have le := oddCount_le (iterate (2^s*q + i.val) (s+t)) 1
  omega

private theorem zero_clock (q s : Nat) : oddCount (2^s*q) s = 0 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Nat.pow_succ', Nat.mul_assoc, oddCount_succ, step_two_mul,
      if_pos (Nat.mul_mod_right 2 _), ih]

/-- The all-zero and all-one suffixes have initial readings 0 and `s`. -/
theorem block_initial (q s : Nat) (i : Fin (2^s)) :
    blockClock q s (first s) 0 ≤ blockClock q s i 0 ∧
    blockClock q s i 0 ≤ blockClock q s (last s) 0 := by
  have endpoint : 2^s*q + (2^s-1) = 2^s*(q+1)-1 := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.two_pow_pos s
    omega
  unfold blockClock first last
  simp only [Nat.add_zero, zero_clock, endpoint,
    oddCount_two_pow_mul_sub_one (q+1) s (Nat.succ_pos q)]
  exact ⟨Nat.zero_le _, oddCount_le _ _⟩

/-- The final readings of the two extreme suffixes control every odd
count if contacts with them have final error at most `d`. -/
theorem block_strip (q s T d : Nat)
    (close : ∀ i r, r = first s ∨ r = last s → Touches (blockClock q s) T i r →
      blockClock q s i T ≤ blockClock q s r T + d ∧
      blockClock q s r T ≤ blockClock q s i T + d) (i : Fin (2^s)) :
    blockClock q s (first s) T ≤ blockClock q s i T + d ∧
    blockClock q s i T ≤ blockClock q s (last s) T + d :=
  strip (block_ticks q s T) d (block_initial q s) close i

/-- State and odd count at the common final horizon. -/
def blockStamp (q s T : Nat) (i : Fin (2^s)) : Nat × Nat :=
  (iterate (2^s*q+i.val) (s+T), blockClock q s i T)

theorem block_sync (q s T : Nat)
    (finalEq : blockClock q s (first s) T = blockClock q s (last s) T)
    (agree : ∀ i r, r = first s ∨ r = last s → Touches (blockClock q s) T i r →
      blockStamp q s T i = blockStamp q s T r) (i j : Fin (2^s)) :
    blockStamp q s T i = blockStamp q s T j :=
  stamps_eq _ (block_ticks q s T) (block_initial q s) finalEq agree i j

end CollatzClockStrip
