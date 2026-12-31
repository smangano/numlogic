import Std

theorem clock (p s : Nat → Nat) (g n : Nat)
    (start : p (s 0) < g)
    (step : ∀ i, i < n → p (s (i+1)) = (p (s i) + 1) % g)
    (ret : s n = s 0) : g ∣ n := by
  have h1 : ∀ i, i ≤ n → p (s i) = (p (s 0) + i) % g := by
    intro i hi
    induction i with
    | zero => exact (Nat.mod_eq_of_lt start).symm
    | succ i ih =>
      rw [step i hi, ih (by omega), Nat.mod_add_mod, Nat.add_assoc]
  have h2 : p (s 0) = (p (s 0) + n) % g := by
    have last := h1 n (Nat.le_refl n)
    rw [ret] at last
    exact last
  have h3 : g ∣ n := by
    have sum := Nat.mod_add_div (p (s 0) + n) g
    rw [← h2] at sum
    exact ⟨_, (Nat.add_left_cancel sum).symm⟩
  exact h3
