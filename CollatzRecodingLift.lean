import CollatzDescent

/-!
# Translating a balanced prefix from 3x+1 to 5x+1

At a fixed finite precision a translator preserves all low-bit agreements
and advances its target by one tick per source tick. Its first output
bit either preserves or complements parity. A prefix with equally many
odd and even ticks therefore has the same odd count in either coding.
-/

namespace BooleanMachine

open CollatzDescent

def step5 (x : Nat) : Nat := if x % 2 = 0 then x/2 else (5*x+1)/2

structure Translator (N : Nat) (H : Nat → Nat) : Prop where
  iso : ∀ n, n ≤ N → ∀ x y : Nat, (H x % 2^n = H y % 2^n ↔ x % 2^n = y % 2^n)
  clock : ∀ n, n < N → ∀ x, H (step x) % 2^n = step5 (H x) % 2^n

/-- The next h output bits after reading the first k input bits. -/
def sectionAt (H : Nat → Nat) (k h p z : Nat) := H (p + 2^k*z) / 2^k % 2^h

theorem step5_add (x t : Nat) :
    step5 (x+2*t) = step5 x + (if x%2=0 then 1 else 5)*t := by
  unfold step5
  rw [Nat.add_mul_mod_self_left]
  split <;> omega

theorem step5_congr {n x y : Nat} (e : x % 2^(n+1) = y % 2^(n+1)) :
    step5 x % 2^n = step5 y % 2^n := by
  have cut (a : Nat) : step5 a % 2^n = step5 (a % 2^(n+1)) % 2^n := by
    have split : a = a % 2^(n+1) + 2*(2^n*(a / 2^(n+1))) := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ', Nat.mod_add_div]
    conv => lhs; rw [split, step5_add, Nat.mul_left_comm _ (2^n),
      Nat.add_mul_mod_self_left]
  rw [cut x, cut y, e]

private theorem translator_aux {N : Nat} {H : Nat → Nat} (tr : Translator N H)
    (k h p y : Nat) (room : k+h ≤ N) (ey : H p % 2^k = y % 2^k) :
    ∃ B : Nat, ∀ z w : Nat,
      H (p + 2^k*z) % 2^(k+h) = (y + 2^k*w) % 2^(k+h) →
      H (iterate (p + 2^k*z) k) % 2^h =
        (B + 5^(if H 0 % 2 = 0 then oddCount p k else k - oddCount p k) * w) % 2^h := by
  induction k generalizing p y with
  | zero =>
    refine ⟨y, fun z w eq => ?_⟩
    simpa using eq
  | succ k ih =>
    have parity : y % 2 = H 0 % 2 ↔ p % 2 = 0 := by
      have ey1 := congrArg (· % 2) ey
      dsimp only at ey1
      have d : 2 ∣ 2^(k+1) := ⟨2^k, Nat.pow_succ'⟩
      rw [Nat.mod_mod_of_dvd _ d, Nat.mod_mod_of_dvd _ d] at ey1
      rw [← ey1]
      simpa using tr.iso 1 (by omega) p 0
    have decomp :
        (if H 0 % 2 = 0 then oddCount p (k+1) else k+1 - oddCount p (k+1)) =
          (if H 0 % 2 = 0 then oddCount (step p) k else k - oddCount (step p) k)
          + (if y % 2 = 0 then 0 else 1) := by
      have := oddCount_le (step p) k
      rw [oddCount_succ]
      split <;> split <;> split <;> omega
    have ey' : H (step p) % 2^k = step5 y % 2^k := by
      rw [tr.clock _ (by omega)]
      exact step5_congr ey
    obtain ⟨B, rest⟩ := ih (step p) (step5 y) (by omega) ey'
    refine ⟨B, fun z w eq => ?_⟩
    rw [show k+1+h = k+h+1 by omega] at eq
    have next := (tr.clock (k+h) (by omega) _).trans (step5_congr eq)
    have s (a : Nat) : 2^(k+1)*a = 2*(2^k*a) := by
      rw [Nat.pow_succ', Nat.mul_assoc]
    rw [s, s, step_add_two_mul, step5_add, Nat.mul_left_comm (stepScale p),
      Nat.mul_left_comm (if y % 2 = 0 then 1 else 5)] at next
    have pow : 5^(if y % 2 = 0 then 0 else 1) = (if y % 2 = 0 then 1 else 5) := by
      split <;> rfl
    rw [iterate_succ, s, step_add_two_mul, Nat.mul_left_comm (stepScale p),
      decomp, Nat.pow_add, pow, Nat.mul_assoc]
    exact rest _ _ next

/-- The translated output after a balanced prefix has an affine expression
in the translated high word. Its slope is independent of the prefix order. -/
theorem recoding_lift {N : Nat} {H : Nat → Nat} (tr : Translator N H)
    (k h p : Nat) (room : k+h ≤ N) (balanced : k = 2 * oddCount p k) :
    ∃ B : Nat, ∀ z : Nat, H (iterate (p + 2^k*z) k) % 2^h =
      (B + 5^(oddCount p k) * sectionAt H k h p z) % 2^h := by
  obtain ⟨B, aux⟩ := translator_aux tr k h p (H p % 2^k) room (Nat.mod_mod _ _).symm
  refine ⟨B, fun z => ?_⟩
  have low : H (p + 2^k*z) % 2^k = H p % 2^k :=
    (tr.iso k (by omega) _ _).mpr (Nat.add_mul_mod_self_left _ _ _)
  have lift := aux z (H (p + 2^k*z) / 2^k) (by rw [← low, Nat.mod_add_div])
  have cnt : (if H 0 % 2 = 0 then oddCount p k else k - oddCount p k) = oddCount p k := by
    split <;> omega
  rw [cnt] at lift
  rw [lift, sectionAt, Nat.add_mod, Nat.add_mod B (_ * (_ % _)), Nat.mul_mod_mod]

end BooleanMachine
