import SmallMachine315Digits
import SmallMachine315Projection

/-!
# All periodic points of machine 315

Deleting a low base-four digit preserves periodicity. For a nonzero
quotient on a cycle, the two phases have opposite parity. This forces
the next low digit and determines the entire lift. No entry or
boundedness assumption is used.
-/

namespace SmallMachine315
open SmallMachineSlow

private def extend (u : Nat) := 4*u + 1 + u%2

private theorem extend_step (u : Nat) (alt : u%2 + tick 315 u % 2 = 1) :
    tick 315 (extend u) = extend (tick 315 u) := by
  unfold extend
  rcases (show u%2 = 0 ∨ u%2 = 1 by omega) with h | h
  · rw [h, Nat.add_zero, (arithmetic.2 u).2.1]
    omega
  · rw [h, Nat.add_assoc, (arithmetic.2 u).2.2.1]
    omega

/-- The scanner exchanges the two stated integers at every positive length. -/
theorem swap (m : Nat) (hm : 0 < m) :
    tick 315 (first m) = second m ∧ tick 315 (second m) = first m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m
      decide +kernel
    have pos : 0 < m := by omega
    obtain ⟨a,b⟩ := ih pos
    have parity := opposite m pos
    rw [first_succ m pos, second_succ m pos]
    change tick 315 (extend (first m)) = extend (second m) ∧
      tick 315 (extend (second m)) = extend (first m)
    rw [extend_step _ (by rw [a]; omega), extend_step _ (by rw [b]; omega), a, b]
    exact ⟨rfl,rfl⟩

/-- If a periodic point steps into a listed pair, it belongs to the
pair itself, since all subsequent ticks stay there. -/
private theorem pair_back {x m : Nat} (h : Periodic x) (hm : 0 < m)
    (step : tick 315 x = first m ∨ tick 315 x = second m) :
    x = first m ∨ x = second m := by
  have later (t : Nat) : run 315 x (t+1) = first m ∨ run 315 x (t+1) = second m := by
    induction t with
    | zero => exact step
    | succ t ih =>
      obtain ⟨a,b⟩ := swap m hm
      rw [run]
      rcases ih with e | e
      · exact Or.inr (by rw [e, a])
      · exact Or.inl (by rw [e, b])
  obtain ⟨p,hp,ret⟩ := h
  have mem := later (p-1)
  rwa [Nat.sub_add_cancel hp, ret] at mem

/-- Three consecutive nonzero low digits suffice. If the current quotient
is odd, the current digit must be 2 to avoid a zero on the next tick.
If the next quotient is odd, the next digit must itself be 2. -/
private theorem forced_next {x : Nat} (h : Periodic x) (hx : 0 < x)
    (alt : x/4%2 + tick 315 (x/4)%2 = 1) :
    tick 315 x = extend (tick 315 (x/4)) := by
  have d (t : Nat) := (h.advance t).nonzero_digit (run_positive hx t)
  have one : tick 315 x % 4 ≠ 0 := d 1
  have two : tick 315 (tick 315 x) % 4 ≠ 0 := d 2
  obtain ⟨high,low⟩ := split_digit x (d 0)
  have next := (split_digit _ one).2
  unfold extend
  split at low <;> split at next <;> omega

private theorem complete {x : Nat} (h : Periodic x) (hx : 0 < x) :
    ∃ m, 0 < m ∧ (x = first m ∨ x = second m) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases base : x/4 = 0
    · refine ⟨1, by decide, pair_back h (by decide) ?_⟩
      change tick 315 x = 2 ∨ tick 315 x = 3
      obtain ⟨high,low⟩ := split_digit x (h.nonzero_digit hx)
      rw [base, arithmetic.1] at high
      split at low <;> omega
    obtain ⟨m,hm,mem⟩ := ih (x/4) (by omega) h.project (by omega)
    obtain ⟨a,b⟩ := swap m hm
    have parity := opposite m hm
    have alt : x/4%2 + tick 315 (x/4)%2 = 1 := by
      rcases mem with e | e
      · rw [e, a]; exact parity
      · rw [e, b]; omega
    refine ⟨m+1, by omega, pair_back h (by omega) ?_⟩
    rw [forced_next h hx alt, first_succ m hm, second_succ m hm]
    rcases mem with e | e
    · rw [e, a]; exact Or.inr rfl
    · rw [e, b]; exact Or.inl rfl

/-- The complete list, with an unrestricted existential period on the left. -/
theorem periodic_iff (x : Nat) :
    (∃ p, 0 < p ∧ run 315 x p = x) ↔
      x = 0 ∨ ∃ m, 0 < m ∧ (x = first m ∨ x = second m) := by
  constructor
  · intro h
    by_cases hz : x = 0
    · exact Or.inl hz
    exact Or.inr (complete h (by omega))
  · rintro (rfl | ⟨m,hm,mem⟩)
    · exact ⟨1,by decide,arithmetic.1⟩
    obtain ⟨a,b⟩ := swap m hm
    refine ⟨2,by decide,?_⟩
    change tick 315 (tick 315 x) = x
    rcases mem with rfl | rfl
    · rw [a,b]
    · rw [b,a]

theorem fixed_iff (x : Nat) : tick 315 x = x ↔ x = 0 := by
  constructor
  · intro h
    rcases (periodic_iff x).mp ⟨1,by decide,h⟩ with hz | ⟨m,hm,mem⟩
    · exact hz
    have lt := (bounds m hm).2.1
    obtain ⟨a,b⟩ := swap m hm
    rcases mem with rfl | rfl <;> omega
  · rintro rfl
    exact arithmetic.1

/-- Every listed positive point has least period two. -/
theorem period_two_iff (x : Nat) :
    (run 315 x 2 = x ∧ tick 315 x ≠ x) ↔
      ∃ m, 0 < m ∧ (x = first m ∨ x = second m) := by
  constructor
  · rintro ⟨ret,ne⟩
    exact ((periodic_iff x).mp ⟨2,by decide,ret⟩).resolve_left
      (fun hz => ne ((fixed_iff x).mpr hz))
  · rintro ⟨m,hm,mem⟩
    have lt := (bounds m hm).2.1
    obtain ⟨a,b⟩ := swap m hm
    change tick 315 (tick 315 x) = x ∧ tick 315 x ≠ x
    rcases mem with rfl | rfl
    · rw [a,b]; omega
    · rw [b,a]; omega

/-- Restricting to m base-four digits leaves precisely the two members
of the cycle in `swap`. Both lie in the interval by `bounds`. -/
theorem cycle_at_length (m : Nat) (hm : 0 < m) (x : Nat)
    (lo : 4^(m-1) ≤ x) (hi : x < 4^m) :
    (∃ p, 0 < p ∧ run 315 x p = x) ↔ x = first m ∨ x = second m := by
  rw [periodic_iff]
  constructor
  · rintro (hz | ⟨n,hn,mem⟩)
    · have : 0 < 4^(m-1) := Nat.pow_pos (by decide)
      omega
    have bn := bounds n hn
    have eq := length_unique hm hn ⟨lo,hi⟩ (by omega)
    rwa [eq]
  · exact fun mem => Or.inr ⟨m,hm,mem⟩

/-- The full return test at a prescribed positive time. The formulas
are displayed explicitly, and the length is unrestricted. -/
theorem return_iff (x p : Nat) (hp : 0 < p) :
    run 315 x p = x ↔ x = 0 ∨ (p%2 = 0 ∧ ∃ m, 0 < m ∧
      (x = 3 * 4^m / 5 ∨ x = 9 * 4^m / 10)) := by
  by_cases hz : x = 0
  · subst x
    exact iff_of_true (run_zero p) (Or.inl rfl)
  change run 315 x p = x ↔ x = 0 ∨ (p%2 = 0 ∧ ∃ m, 0 < m ∧
    (x = first m ∨ x = second m))
  rw [or_iff_right hz, ← period_two_iff]
  have parity (ret : run 315 x 2 = x) (ne : tick 315 x ≠ x) :
      run 315 x p = x ↔ p%2 = 0 := by
    have even (n : Nat) : run 315 x (2*n) = x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Nat.mul_succ, SmallMachinePump.run_add, ih, ret]
    rcases (show p = 2*(p/2) ∨ p = 2*(p/2)+1 by omega) with e | e
    · exact iff_of_true (by rw [e, even]) (by omega)
    have odd : run 315 x p = tick 315 x := by rw [e, run, even]
    rw [odd]
    omega
  constructor
  · intro ret
    have two := (period_two_iff x).mpr (((periodic_iff x).mp ⟨p,hp,ret⟩).resolve_left hz)
    exact ⟨(parity two.1 two.2).mp ret, two⟩
  · rintro ⟨even,ret,ne⟩
    exact (parity ret ne).mpr even

/-- The same classification for a sequence specified only by the
four arithmetic rules and an initial value. -/
theorem recurrence_classification {f a : Nat → Nat} (hf : Equations f)
    (ha : ∀ t, a (t+1) = f (a t)) (p : Nat) (hp : 0 < p) :
    a p = a 0 ↔ a 0 = 0 ∨ (p%2 = 0 ∧ ∃ m, 0 < m ∧
      (a 0 = 3 * 4^m / 5 ∨ a 0 = 9 * 4^m / 10)) := by
  have agrees (t : Nat) : a t = run 315 (a 0) t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [ha, unique hf, ih, run]
  rw [agrees p, return_iff _ _ hp]

end SmallMachine315
