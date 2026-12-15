import SmallMachineReturns

/-!
# A forced first control cannot persist for four consecutive pairs

When two consecutive pair entrances both have carry 2, the middle
tick is odd and does not wrap. This forces a strict increase of
the entrance residue, and after three such increases it exceeds Q.
-/

namespace SmallMachineGuard
open SmallMachinePairCarry SmallMachineFiveArithmetic

variable {Q x y z w a : Nat}

private theorem odd_eval (ho : x%2=1) : rule false x = (3*x+1)/2 := by
  have h := shortcut (x/2)
  rw [show 2*(x/2)+1 = x by omega] at h
  omega

theorem consecutive (even : Q%2=0) (lt : x<Q) (bit : a<2)
    (allow : a≠0 ∨ delta Q x=false) (step : nextLow Q (nextLow Q x a) 0=y)
    (hx : delta Q x=true) (hy : delta Q y=true) :
    4*y+3*Q=9*x+5 := by
  have ha : a=1 := by simp [hx] at allow; omega
  subst a
  simp only [delta,decide_eq_true_eq] at hx hy
  have m : nextLow Q x 1 = (3*x+1-Q)/2 := by
    rw [nextLow,odd_eval hx.1,Nat.mul_one,Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [m,nextLow,Nat.mul_zero,Nat.add_zero] at step
  rcases Nat.mod_two_eq_zero_or_one ((3*x+1-Q)/2) with e|o
  · rw [rule,if_pos e,Nat.mod_eq_of_lt (by omega)] at step
    omega
  rw [odd_eval o] at step
  by_cases h : (3*((3*x+1-Q)/2)+1)/2<Q
  · rw [Nat.mod_eq_of_lt h] at step
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at step
  omega

theorem no_four {b c : Nat} (even : Q%2=0)
    (lx : x<Q) (ly : y<Q) (lz : z<Q) (lw : w<Q)
    (ba : a<2) (bb : b<2) (bc : c<2)
    (ax : a≠0 ∨ delta Q x=false) (ay : b≠0 ∨ delta Q y=false)
    (az : c≠0 ∨ delta Q z=false)
    (xy : nextLow Q (nextLow Q x a) 0=y)
    (yz : nextLow Q (nextLow Q y b) 0=z)
    (zw : nextLow Q (nextLow Q z c) 0=w) :
    delta Q x=false ∨ delta Q y=false ∨ delta Q z=false ∨ delta Q w=false := by
  by_cases hx : delta Q x=false
  · exact .inl hx
  by_cases hy : delta Q y=false
  · exact .inr (.inl hy)
  by_cases hz : delta Q z=false
  · exact .inr (.inr (.inl hz))
  refine .inr (.inr (.inr ?_))
  rw [← Bool.not_eq_true]
  intro hw
  simp only [Bool.not_eq_false] at hx hy hz
  have exy := consecutive even lx ba ax xy hx hy
  have eyz := consecutive even ly bb ay yz hy hz
  have ezw := consecutive even lz bc az zw hz hw
  simp [delta] at hx
  omega

end SmallMachineGuard
