import Std

/-! Repetitions at a prescribed shift in the Thue–Morse word. -/
namespace CollatzInterleaved

/-- The parity of the sum of the binary digits. -/
def tm : Nat → Nat
  | 0 => 0
  | n+1 => (tm ((n+1)/2) + (n+1)%2) % 2

private theorem tm_small (n : Nat) : tm n < 2 := by
  cases n with
  | zero => rw [tm]; decide
  | succ n => rw [tm]; omega

theorem tm_even (n : Nat) : tm (2*n) = tm n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, tm]
    rw [show (2*n+1+1)/2 = n+1 by omega, show (2*n+1+1)%2 = 0 by omega]
    have := tm_small (n+1)
    omega

theorem tm_odd (n : Nat) : tm (2*n+1) = 1 - tm n := by
  rw [tm, show (2*n+1)/2 = n by omega, show (2*n+1)%2 = 1 by omega]
  have := tm_small n
  omega

private theorem even_edge (n : Nat) (ev : n%2 = 0) : tm n ≠ tm (n+1) := by
  let q := n/2
  have eq : n = 2*q := by dsimp [q]; omega
  rw [eq, tm_even, tm_odd]
  have := tm_small q
  omega

private theorem no_triple (n : Nat) (h₁ : tm n = tm (n+1)) (h₂ : tm (n+1) = tm (n+2)) : False := by
  by_cases ev : n%2 = 0
  · exact even_edge n ev h₁
  · exact even_edge (n+1) (by omega) h₂

private theorem odd_shift_bound {i b k : Nat} (odd : b%2 = 1)
    (same : ∀ h < k, tm (i+h) = tm (i+b+h)) : k ≤ 4 := by
  apply Nat.le_of_not_lt
  intro long
  have alt (h : Nat) (hh : h < 4) : tm (i+h) ≠ tm (i+h+1) := by
    by_cases ev : (i+h)%2 = 0
    · exact even_edge (i+h) ev
    · have left := same h (by omega)
      have right := same (h+1) (by omega)
      simp only [← Nat.add_assoc] at right
      rw [left, right]
      exact even_edge (i+b+h) (by omega)
  let s := (i+1)%2
  let n := (i+s)/2
  have hs : s < 2 := Nat.mod_lt _ (by decide)
  have start : i+s = 2*n+1 := by dsimp [n,s]; omega
  have e₁ := alt s (by omega)
  have e₂ := alt (s+2) (by omega)
  rw [start, show 2*n+1+1 = 2*(n+1) by omega, tm_odd, tm_even] at e₁
  rw [show i+(s+2) = 2*(n+1)+1 by omega,
    show 2*(n+1)+1+1 = 2*(n+2) by omega, tm_odd, tm_even] at e₂
  have := tm_small n
  have := tm_small (n+1)
  have := tm_small (n+2)
  exact no_triple n (by omega) (by omega)

/-- A shift with exactly `a` trailing zero bits admits at most `4 * 2^a`
consecutive equal letters, regardless of the starting position. -/
theorem tm_repeat_bound {i a b k : Nat} (odd : b % 2 = 1)
    (same : ∀ h < k, tm (i+h) = tm (i+2^a*b+h)) : k ≤ 4*2^a := by
  induction a generalizing i k with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one] at *
    exact odd_shift_bound odd same
  | succ a ih =>
    let d := 2^a*b
    have shift : 2^(a+1)*b = 2*d := by simp [d, Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]
    have half (h : Nat) (hh : h < (k+1)/2) : tm (i/2+h) = tm (i/2+2^a*b+h) := by
      have eq := same (2*h) (by omega)
      rw [shift] at eq
      by_cases ev : i%2 = 0
      · rw [show i+2*h = 2*(i/2+h) by omega,
          show i+2*d+2*h = 2*(i/2+d+h) by omega, tm_even, tm_even] at eq
        exact eq
      · rw [show i+2*h = 2*(i/2+h)+1 by omega,
          show i+2*d+2*h = 2*(i/2+d+h)+1 by omega, tm_odd, tm_odd] at eq
        have := tm_small (i/2+h)
        have := tm_small (i/2+d+h)
        change tm (i/2+h) = tm (i/2+d+h)
        omega
    have bound := ih half
    rw [Nat.pow_succ]
    omega

/-- The equal length-four blocks at positions four and eight inflate under
successive Thue–Morse substitutions. -/
theorem tm_scaled_repeat (m h : Nat) (hh : h < 4*2^m) :
    tm (4*2^m+h) = tm (8*2^m+h) := by
  induction m generalizing h with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one] at *
    have cases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
    rcases cases with h₀ | h₀ | h₀ | h₀ <;> subst h <;> simp [tm]
  | succ m ih =>
    rw [Nat.pow_succ] at *
    have eq := ih (h/2) (by omega)
    by_cases ev : h%2 = 0
    · rw [show 4*(2^m*2)+h = 2*(4*2^m+h/2) by omega,
        show 8*(2^m*2)+h = 2*(8*2^m+h/2) by omega, tm_even, tm_even, eq]
    · rw [show 4*(2^m*2)+h = 2*(4*2^m+h/2)+1 by omega,
        show 8*(2^m*2)+h = 2*(8*2^m+h/2)+1 by omega, tm_odd, tm_odd, eq]

end CollatzInterleaved
