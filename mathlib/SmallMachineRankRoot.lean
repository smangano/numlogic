import SmallMachineRankShadow
import Mathlib.Tactic.Ring

/-!
# Powers of two in a prescribed unit class modulo a power of three

Cubing a period for the first s+1 ternary digits produces the next
period. The old period advances the next digit by a nonzero residue.
This gives existence of the discrete logarithm without using a
classification of unit groups.
-/
namespace SmallMachineRank.Basin

private theorem period_digit (s : ℕ) :
    ∃ c : ℕ, 2^(2*3^s) = 1 + 3^(s+1)*(1+3*c) := by
  induction s with
  | zero => exact ⟨0,rfl⟩
  | succ s ih =>
    obtain ⟨c,e⟩ := ih
    refine ⟨c + 3^s*(1+3*c)^2 + (3^s)^2*(1+3*c)^3,?_⟩
    rw [Nat.pow_succ 3 s,← Nat.mul_assoc,Nat.pow_mul,e,Nat.pow_succ 3 s]
    ring

private theorem next_digit {d : ℕ} (hd : 0 < d) (x c : ℕ) :
    (x*(1+d*(1+3*c))) % d = x % d ∧
    (x*(1+d*(1+3*c))) / d % 3 = (x/d+x) % 3 := by
  rw [show x*(1+d*(1+3*c)) = x + (x+3*(x*c))*d by ring]
  rw [Nat.add_mul_mod_self_right,Nat.add_mul_div_right _ _ hd,← Nat.add_assoc,
      Nat.mul_comm 3,Nat.add_mul_mod_self_right]
  exact ⟨rfl,rfl⟩

private theorem digits {x y d : ℕ} (lo : x % d = y % d) (hi : x/d%3 = y/d%3) :
    x % (d*3) = y % (d*3) := by
  have f (n : ℕ) : n % d + d * (n / d % 3) = n % (d*3) := by
    simpa only [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] using
      Nat.mod_add_div (n % (d*3)) d
  rw [← f x,← f y,lo,hi]

private theorem lift_digit (M s k : ℕ) (hm : M % 3 ≠ 0)
    (lo : 2^k % 3^(s+1) = M % 3^(s+1)) :
    ∃ j : ℕ, 2^j % 3^(s+1+1) = M % 3^(s+1+1) := by
  let d := 3^(s+1)
  let p := 2*3^s
  have div : 3 ∣ d := Nat.pow_dvd_pow 3 (by omega : 1 ≤ s+1)
  obtain ⟨c,e⟩ := period_digit s
  have step (i : ℕ) :
      2^(i+p) % d = 2^i % d ∧ 2^(i+p) / d % 3 = (2^i/d+2^i)%3 := by
    rw [Nat.pow_add,show 2^p = 1+d*(1+3*c) from e]
    exact next_digit (Nat.pow_pos (by decide)) _ _
  have h1 := step k
  have h2 := step (k+p)
  have congr (i : ℕ) (h : 2^i % d = M % d) : 2^i % 3 = M % 3 := by
    rw [← Nat.mod_mod_of_dvd (2^i) div,h,Nat.mod_mod_of_dvd M div]
  have l1 := h1.1.trans lo
  have l2 := h2.1.trans l1
  have u := congr k lo
  have v := congr _ l1
  have cases : 2^k/d%3 = M/d%3 ∨ 2^(k+p)/d%3 = M/d%3 ∨ 2^(k+p+p)/d%3 = M/d%3 := by
    have f := h1.2
    have g := h2.2
    rw [Nat.add_mod,u] at f
    rw [Nat.add_mod,v,f] at g
    rw [g,f]
    have digit (x : ℕ) : x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 := by omega
    rcases digit (2^k/d) with a|a|a <;> rcases digit (M/d) with b|b|b <;>
      rcases (show M%3 = 1 ∨ M%3 = 2 by omega) with r|r <;> rw [a,b,r] <;> decide
  rw [Nat.pow_succ 3 (s+1)]
  rcases cases with h|h|h
  · exact ⟨k,digits lo h⟩
  · exact ⟨k+p,digits l1 h⟩
  · exact ⟨k+p+p,digits l2 h⟩

theorem power_unit (M s : ℕ) (hm : s = 0 ∨ M % 3 ≠ 0) :
    ∃ k : ℕ, 2^k % 3^s = M % 3^s := by
  cases s with
  | zero => exact ⟨0,by rw [Nat.pow_zero 3,Nat.mod_one,Nat.mod_one]⟩
  | succ s =>
    have nz : M % 3 ≠ 0 := hm.resolve_left (by omega)
    clear hm
    induction s with
    | zero =>
      by_cases h : M % 3 = 1
      · exact ⟨0,h.symm⟩
      · exact ⟨1,show 2 = M % 3 by omega⟩
    | succ s ih =>
      obtain ⟨k,lo⟩ := ih
      exact lift_digit M s k nz lo

theorem period_large (s D L : ℕ) (hd : 0 < D) :
    ∃ A : ℕ, L ≤ A ∧ A % D = 0 ∧ 2^A % 3^s = 1 % 3^s := by
  obtain ⟨c,h⟩ := period_digit s
  have e : 2^(2*3^s) % 3^s = 1 % 3^s := by
    rw [h,Nat.pow_succ,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  refine ⟨(2*3^s)*(L*D),?_,?_,?_⟩
  · exact Nat.le_trans (Nat.le_mul_of_pos_right _ hd)
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))))
  · rw [← Nat.mul_assoc,Nat.mul_mod_left]
  rw [Nat.pow_mul,Nat.pow_mod,e,← Nat.pow_mod,Nat.one_pow]

end SmallMachineRank.Basin
