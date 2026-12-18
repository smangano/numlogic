import SmallMachineDelayed

/-!
# Ternary and affine bounds when all first ticks are even

Each pair sends t to t/4 or (3t+2)/4. Both preserve t ≡ 2 mod 3.
Keeping the multiplier in the error estimate makes the upper bound
strict, including when no pair is taken.
-/
namespace SmallMachineReturnDigits
open SmallMachineProgram SmallMachineDelayed SmallMachineFiveArithmetic

private theorem pair {t : Nat} (even : t%2=0) (mod : t%3=2) :
    let y := rule false (rule false t)
    let e := rule false t%2
    y%3=2 ∧ ((e=0 ∧ 4*y=t) ∨ (e=1 ∧ 4*y=3*t+2)) := by
  have a : rule false t=t/2 := by rw [rule,if_pos even]
  dsimp only
  rw [a]
  rcases Nat.mod_two_eq_zero_or_one (t/2) with z|o
  · rw [rule,if_pos z]; omega
  · have b := shortcut (t/2/2)
    rw [show 2*(t/2/2)+1=t/2 by omega] at b
    omega

private theorem expand {t y d h m e : Nat}
    (lo : m*y≤d*h) (hi : d*h+2*m≤m*y+2*d)
    (step : (e=0 ∧ 4*y=t) ∨ (e=1 ∧ 4*y=3*t+2)) :
    (3^e*m)*t ≤ (4*d)*h ∧ (4*d)*h+2*(3^e*m) ≤ (3^e*m)*t+2*(4*d) := by
  rw [Nat.mul_assoc 4 d h,Nat.mul_assoc (3^e) m t]
  rcases step with ⟨rfl,b⟩|⟨rfl,b⟩
  · rw [← b,Nat.mul_left_comm m 4,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
    omega
  · have f := congrArg (m * ·) b
    dsimp only at f
    rw [Nat.mul_left_comm m 4,Nat.mul_add,Nat.mul_left_comm m 3] at f
    rw [Nat.pow_one]
    omega

private theorem bounds {n t : Nat} (h : ∀ i<n, bit t (2*i)=0) (mod : t%3=2) :
    let H := finish t (2*n)
    let M := 3^(ones t (2*n))
    H%3=2 ∧ M*t ≤ 4^n*H ∧ 4^n*H + 2*M ≤ M*t + 2*4^n := by
  induction n generalizing t with
  | zero => simp [finish,ones,mod]
  | succ n ih =>
    have e : t%2=0 := h 0 (by omega)
    have tail (i : Nat) (b : i<n) : bit (rule false (rule false t)) (2*i)=0 := by
      have u := h (i+1) (by omega)
      rwa [show 2*(i+1)=2*i+1+1 by omega,bit,bit] at u
    obtain ⟨r,s⟩ := pair e mod
    obtain ⟨v,lo,hi⟩ := ih tail r
    dsimp only
    rw [show 2*(n+1)=2*n+1+1 by omega,finish,finish,ones,ones,e,Nat.zero_add,
        Nat.pow_add 3,Nat.pow_succ' (n:=n)]
    exact ⟨v,expand lo hi s⟩

theorem sparse {n t : Nat} (h : ∀ i<n, bit t (2*i)=0) (mod : t%3=2) :
    let H := finish t (2*n)
    let M := 3^(ones t (2*n))
    H%3=2 ∧ M*t ≤ 4^n*H ∧ 4^n*H < M*t + 2*4^n := by
  obtain ⟨r,lo,hi⟩ := bounds h mod
  have pos : 0<3^(ones t (2*n)) := Nat.pow_pos (by decide)
  exact ⟨r,lo,by omega⟩

end SmallMachineReturnDigits
