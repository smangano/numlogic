import CollatzDescent

/-!
# A control for arguments based only on binary lifting

The shortcut 3n+5 map on natural numbers obeys the same affine lifting
rule as 3n+1, with the same dependence on parity. The finite input 19
never returns to odd density at most 7/13 under this different map.
-/

namespace CollatzTailControl

open CollatzDescent

def advance (c n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3*n+c) / 2

def run (c n : Nat) : Nat → Nat
  | 0 => n
  | t+1 => run c (advance c n) t

def odds (c n : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => (if n % 2 = 0 then 0 else 1) + odds c (advance c n) t

private theorem lift_one (c n q : Nat) :
    advance c (n+2*q) = advance c n + stepScale n * q := by
  unfold advance stepScale
  rw [Nat.add_mul_mod_self_left]
  split <;> omega

/-- The entire lift, including its parity count, is independent of
the additive constant once the input's branch choices are known. -/
theorem lift (c a q w : Nat) :
    run c (a + 2^w*q) w = run c a w + 3^odds c a w * q ∧
    odds c (a + 2^w*q) w = odds c a w := by
  induction w generalizing a q with
  | zero => simp [run, odds]
  | succ w ih =>
    have shift : a + 2^(w+1)*q = a + 2*(2^w*q) := by rw [Nat.pow_succ]; ac_rfl
    rw [shift, run, run, odds, odds, Nat.add_mul_mod_self_left, lift_one,
      Nat.mul_left_comm (stepScale a)]
    obtain ⟨endpoint, count⟩ := ih (advance c a) (stepScale a * q)
    rw [endpoint, count, stepScale_eq_pow, Nat.pow_add]
    exact ⟨by ac_rfl, rfl⟩

theorem cycle : (List.range 6).map (run 5 19) = [19,31,49,76,38,19] := by decide

/-- Every full lap contributes three odd inputs. The three odd
inputs come first, so no positive prefix satisfies the return test. -/
theorem no_return (j : Nat) (positive : 0 < j) : 7*j < 13*odds 5 19 j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 => omega
    | 1 | 2 | 3 | 4 | 5 => decide
    | k+6 =>
      have prev := ih (k+1) (by omega) (by omega)
      have lap : odds 5 19 (k+6) = 3 + odds 5 19 (k+1) := by
        change 1 + (1 + (1 + (0 + (0 + odds 5 19 (k+1))))) = _
        omega
      rw [lap]
      omega

end CollatzTailControl
