import Std

-- Arithmetic core of OELClock.Valid.return_dvd, without any scanner.
theorem clock (p s : Nat → Nat) (g n : Nat)
    (start : p (s 0) < g)
    (step : ∀ i, i < n → p (s (i+1)) = (p (s i) + 1) % g)
    (ret : s n = s 0) : g ∣ n := by
  have phase (i : Nat) (hi : i ≤ n) : p (s i) = (p (s 0) + i) % g := by
    induction i with
    | zero => exact (Nat.mod_eq_of_lt start).symm
    | succ i ih =>
      rw [step i hi, ih (by omega), Nat.mod_add_mod, Nat.add_assoc]
  have sum := Nat.mod_add_div (p (s 0) + n) g
  rw [← phase n (Nat.le_refl n), ret] at sum
  exact ⟨_, (Nat.add_left_cancel sum).symm⟩
