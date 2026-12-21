import SmallMachine315Classification
import SmallMachine315Frames

/-!
# Absorption of an arbitrary number of 012 blocks on scanner 315

The twelve phases handle all repeat counts. Alternating parity allows us
to append any length of the background 1212… while the scanner runs.
To pin down the *first* periodic point we distinguish just the last two
frames before entry. The cycle classification rules out longer returns.
-/

namespace SmallMachine315
open SmallMachineSlow SmallMachinePump

/-- Appending a digit to Z adds exactly the next symbol of 1212… . -/
theorem Z_succ (h r : Nat) : Z h (r+1) = 4 * Z h r + 1 + r%2 := by
  have odd : suffix r (core h) % 2 = r%2 := by
    induction r with
    | zero => cases h <;> rw [suffix, core] <;> omega
    | succ r ih => rw [suffix]; omega
  rw [Z, suffix, odd]
  rfl

private theorem suffix_add (r s x : Nat) :
    suffix (r+s) x = suffix s (suffix r x) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [← Nat.add_assoc, suffix, suffix, ih]

private theorem suffix_injective (r x y : Nat) (e : suffix r x = suffix r y) :
    x = y := by
  induction r with
  | zero => exact e
  | succ r ih =>
    rw [suffix, suffix] at e
    apply ih
    omega

private theorem tick_extend (x : Nat) (a : x%2 + tick 315 x % 2 = 1) :
    tick 315 (4*x + 1 + x%2) = 4*tick 315 x + 1 + tick 315 x % 2 := by
  rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with h | h
  · rw [h, Nat.add_zero, (arithmetic.2 x).2.1]
    omega
  · rw [h, Nat.add_assoc, (arithmetic.2 x).2.2.1]
    omega

private theorem tick_suffix (x r : Nat) (a : x%2 + tick 315 x % 2 = 1) :
    tick 315 (suffix r x) = suffix r (tick 315 x) ∧
    suffix r x % 2 + suffix r (tick 315 x) % 2 = 1 := by
  induction r with
  | zero => exact ⟨rfl, a⟩
  | succ r ih =>
    have alt : suffix r x % 2 + tick 315 (suffix r x) % 2 = 1 := by
      rw [ih.1]
      exact ih.2
    rw [suffix, suffix, tick_extend _ alt, ih.1]
    exact ⟨rfl, by omega⟩

theorem frames_suffix (h r t : Nat) (ht : t ≤ 12) :
    run 315 (Z (h+1) r) t = suffix r (run 315 (core (h+1)) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have a := frames_parity h t (by omega)
    have b := frames_parity h (t+1) ht
    rw [run, ih (by omega), run]
    apply (tick_suffix _ _ _).1
    rw [run] at b
    omega

private theorem suffix_bounds {x a b : Nat} (r : Nat) (bounds : 2^a ≤ x ∧ x < 2^b) :
    2^(a+2*r) ≤ suffix r x ∧ suffix r x < 2^(b+2*r) := by
  induction r with
  | zero => simpa [suffix] using bounds
  | succ r ih =>
    rw [suffix, show a+2*(r+1) = a+2*r+2 by omega, show b+2*(r+1) = b+2*r+2 by omega,
      Nat.pow_add 2 (a+2*r) 2, Nat.pow_add 2 (b+2*r) 2]
    omega

/-- For every suffix length the only gains within a round occur at ticks 8 and 10. -/
theorem absorption_width (h r t : Nat) (hh : 0 < h) (ht : t ≤ 12) :
    (run 315 (Z h r) t).log2 + 1 =
      6*h + 6 + 2*r + (if 8 ≤ t then 1 else 0) + (if 10 ≤ t then 1 else 0) := by
  obtain _ | h := h
  · omega
  rw [frames_suffix _ _ _ ht]
  let w := 12 + 6*h + (if 8 ≤ t then 1 else 0) + (if 10 ≤ t then 1 else 0)
  have bounds : 2^(w-1+2*r) ≤ suffix r (run 315 (core (h+1)) t) ∧
      suffix r (run 315 (core (h+1)) t) < 2^(w+2*r) :=
    suffix_bounds r (frames_bounds h t ht)
  have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) bounds.1
  have eq := (Nat.log2_eq_iff (Nat.ne_of_gt pos) (k := w-1+2*r)).mpr
    ⟨bounds.1, by rw [show w-1+2*r+1 = w+2*r by omega]; exact bounds.2⟩
  omega

/-- One round removes a triple, appending four alternating low digits. -/
theorem absorption (h r : Nat) (hh : 0 < h) :
    run 315 (Z h r) 12 = Z (h-1) (r+4) := by
  obtain _ | h := h
  · omega
  rw [frames_suffix h r 12 (by decide), frames_twelve, ← suffix_add, Nat.add_comm 4]
  rfl

/-- The suffix grows by four digits per round. -/
theorem absorption_iter (h r j : Nat) :
    run 315 (Z (h+j) r) (12*j) = Z h (r+4*j) := by
  induction j generalizing r with
  | zero => simp [run]
  | succ j ih =>
    rw [show 12*(j+1) = 12 + 12*j by omega, run_add, absorption _ _ (by omega)]
    rw [show h+(j+1)-1 = h+j by omega, ih]
    congr 1
    omega

/-- A two-step return detects every periodic point, including zero. -/
theorem periodic_at (x t : Nat) :
    Periodic (run 315 x t) ↔ run 315 x (t+2) = run 315 x t := by
  rw [run_add]
  constructor
  · rintro ⟨p, hp, e⟩
    rcases (return_iff _ p hp).mp e with hz | ⟨_, member⟩
    · exact (return_iff _ 2 (by decide)).mpr (.inl hz)
    · exact (return_iff _ 2 (by decide)).mpr (.inr ⟨rfl, member⟩)
  · exact fun e => ⟨2, by decide, e⟩

theorem periodic_later {x t u : Nat} (e : Periodic (run 315 x t)) (le : t ≤ u) :
    Periodic (run 315 x u) := by
  rw [periodic_at] at e ⊢
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [show t+d+2 = t+2+d by omega, run_add 315 x (t+2), e, ← run_add]

private theorem last_round (r : Nat) :
    Periodic (run 315 (Z 1 r) 10) ∧ ¬Periodic (run 315 (Z 1 r) 9) := by
  rw [periodic_at, periodic_at, frames_suffix 0 r 12 (by decide),
      frames_suffix 0 r 10 (by decide), frames_suffix 0 r 11 (by decide),
      frames_suffix 0 r 9 (by decide)]
  constructor
  · exact congrArg (suffix r) (by decide +kernel)
  · exact fun e => (show run 315 (core 1) 11 ≠ run 315 (core 1) 9 by decide +kernel)
      (suffix_injective r _ _ e)

/-- Exact first cycle entry, for all positive block counts and all suffix lengths. -/
theorem first_entry (h r t : Nat) (hh : 0 < h) :
    Periodic (run 315 (Z h r) t) ↔ 12*h-2 ≤ t := by
  let j := h-1
  have eh : h = 1+j := by omega
  have pair : Periodic (run 315 (Z h r) (12*j+10)) ∧
      ¬Periodic (run 315 (Z h r) (12*j+9)) := by
    rw [run_add, run_add, eh, absorption_iter]
    exact last_round _
  constructor
  · intro e
    apply Nat.le_of_not_lt
    intro lt
    exact pair.2 (periodic_later e (by omega))
  · intro le
    exact periodic_later pair.1 (by omega)

/-- When the last triple is gone the remaining word is already periodic. -/
theorem empty_core_periodic (r : Nat) : Periodic (Z 0 r) := by
  have value : Z 0 r = first (3+r) := by
    induction r with
    | zero => decide +kernel
    | succ r ih =>
      rw [← Nat.add_assoc, first_succ (3+r) (by omega), ← ih]
      rfl
  exact (periodic_iff _).mpr (.inr ⟨3+r, by omega, .inl value⟩)

end SmallMachine315
