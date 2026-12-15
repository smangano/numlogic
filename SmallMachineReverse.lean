import SmallMachinePairCarry

/-!
# A necessary divisibility test when reading a return backwards

D*y+N divisible by Q means the target row y agrees with −N/D at
precision Q if D is odd. Across an unwired tick the previous row
satisfies the lifted congruence at precision 2Q.
-/

namespace SmallMachineReverse
open SmallMachinePairCarry SmallMachineFiveArithmetic

variable {Q D N x a : Nat}

def numerator (x D N : Nat) := 2*N+x%2*D
def denominator (x D : Nat) := 3^(x%2)*D

private theorem exact_tick (x D N : Nat) :
    denominator x D*x+numerator x D N = 2*(D*rule false x+N) := by
  unfold denominator numerator
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · rw [rule,if_pos h,h,show x = 2*(x/2) by omega]; grind
  · have e := shortcut (x/2)
    rw [show 2*(x/2)+1=x by omega] at e
    rw [h,e,show x=2*(x/2)+1 by omega]
    rw [show (2*(x/2)+1)/2=x/2 by omega]; grind

theorem backward (even : Q%2=0) (matchRow : Q ∣ D*nextLow Q x a+N) :
    Q ∣ denominator x D*x+numerator x D N := by
  rw [exact_tick]
  rw [Nat.dvd_iff_mod_eq_zero,nextLow,← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod,Nat.mul_add,
      Nat.add_right_comm] at matchRow
  have h : Q ∣ D*rule false x+N+D*(Q/2*a) := Nat.dvd_of_mod_eq_zero matchRow
  have e : 2*(D*(Q/2*a)) = Q*(D*a) := by
    rw [Nat.mul_left_comm, ←Nat.mul_assoc 2,show 2*(Q/2)=Q by omega, Nat.mul_left_comm]
  have twice := Nat.dvd_mul_left_of_dvd h 2
  rw [Nat.mul_add,e] at twice
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right Q (D*a))).mpr twice

theorem unwired (matchRow : Q ∣ D*nextLow Q x 0+N) :
    2*Q ∣ denominator x D*x+numerator x D N := by
  rw [exact_tick]
  rw [nextLow,Nat.mul_zero,Nat.add_zero,Nat.dvd_iff_mod_eq_zero,
    ← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod] at matchRow
  exact Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mod_eq_zero matchRow)

theorem lower_half (lt : x<Q) (odd : D%2=1) (small : N<Q)
    (eq : 2*Q ∣ D*x+N) : ∃ h, 2*h<D ∧ 2*Q*h=D*x+N := by
  obtain ⟨h,e⟩ := eq
  refine ⟨h,?_,e.symm⟩
  have b := Nat.mul_le_mul_left D (Nat.le_of_lt lt)
  have c : Q*(2*h)<Q*(D+1) := by
    rw [Nat.mul_left_comm, Nat.mul_add Q D 1, Nat.mul_one, Nat.mul_comm Q D]
    rw [Nat.mul_assoc] at e
    omega
  have := Nat.lt_of_mul_lt_mul_left c
  omega

theorem two_odd (even : Q%2=0) (odd : D%2=1) (small : 2*N+D<Q)
    (lt : x<Q) (hx : x%2=1) (hm : (nextLow Q x a)%2=1)
    (eq : Q ∣ D*nextLow Q (nextLow Q x a) 0+N) :
    (∃ h, 2*h<3*D ∧ 2*Q*h=3*D*nextLow Q x a+(2*N+D)) ∧
    Q ∣ 9*D*x+(4*N+5*D) := by
  have m := unwired eq
  have t := backward even (Nat.dvd_trans (Nat.dvd_mul_left _ 2) m)
  simp only [denominator,numerator,hx,hm,Nat.pow_one,Nat.one_mul] at m t
  refine ⟨lower_half (Nat.mod_lt _ (by omega)) (by omega) small m,?_⟩
  rw [← Nat.mul_assoc, show 2*(2*N+D)+3*D=4*N+5*D by omega] at t
  exact t

end SmallMachineReverse
