import CollatzMersenneHard
import CollatzMersenneHardLift

namespace CollatzMersenneHardRealization

open CollatzDescent CollatzMersenneHard CollatzMersenneHardLift
open CollatzMersenneMerges (mersenne)

/-- Every positive number of adjacent returns is realized by an entire
progression of odd parameters in the hard family. -/
theorem odd_hard_merger (j : Nat) (positive : 0<j) :
    ∃ a < 2^(2*j+3), a%2=1 ∧ ∀ k,
      let m := a+2^(2*j+3)*k
      let s := 2*3^m
      let t := 8+2*j
      iterate (mersenne s) (s+t) = iterate (mersenne (s+1)) (s+1+t) ∧
      oddCount (mersenne s) (s+t) = oddCount (mersenne (s+1)) (s+1+t) := by
  let b := 4^j
  let p := if j%2=0 then 3 else 1
  let target := 1+b*p
  have width : 2^(2*j+2+1)=b*8 := by
    dsimp [b]
    rw [show 2*j+2+1=2*j+3 by omega, Nat.pow_add, Nat.pow_mul, show (2:Nat)^2=4 by decide,
      show (2:Nat)^3=8 by decide]
  have pdist : p ≤ 3 := by dsimp [p]; split <;> decide
  have bpos : 0 < b := Nat.pow_pos (by decide)
  have tlow : target < b*8 := by
    have scale := Nat.mul_le_mul_left b pdist
    dsimp only [target]
    omega
  have odd : target%2=1 := by
    have even : b%2=0 := by
      dsimp [b]
      rw [Nat.pow_mod, show (4:Nat)%2=0 by decide, Nat.zero_pow (by omega)]
    dsimp [target]
    rw [Nat.add_mod, Nat.mul_mod, even]
    simp
  have exit : (3^j*p)%8=3 := by
    rw [Nat.mul_mod, power_three_mod_eight]
    dsimp [p]
    split <;> simp_all
  obtain ⟨a, small, parity, all⟩ := realize_odd_crest_progression (2*j+2) target odd
  refine ⟨a,by simpa only [show 2*j+2+1=2*j+3 by omega] using small,parity,?_⟩
  intro k
  dsimp only
  obtain ⟨q, crest, residue⟩ := all k
  rw [width, Nat.mod_eq_of_lt tlow] at residue
  let z := (7+18*q)/(b*8)
  have split : 7+18*q=target+b*8*z := by
    exact (residue ▸ Nat.mod_add_div (7+18*q) (b*8)).symm
  have form : 7+18*q=1+b*(p+8*z) := by
    rw [split, show target=1+b*p by rfl, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
  have terminal : (3^j*(p+8*z))%8=3 := by
    rw [Nat.mul_add, Nat.mul_left_comm (3^j) 8, Nat.add_mul_mod_self_left]
    exact exit
  simp only [show 2*j+2+1=2*j+3 by omega] at crest
  exact mersenne_adjacent_merger _ q j (p+8*z) crest form terminal

private theorem even_exit_residue (j : Nat) :
    ∃ p<320, p%2=0 ∧ (1+8^j*p)%5=0 ∧ (3^j*p)%64=60 := by
  let b := 8^j
  let c := 60*3^(15*j)
  let raw := 65*c+64*b^3
  let p := raw%320
  have reduction (d : Nat) (divides : d∣320) : p%d=raw%d :=
    Nat.mod_mod_of_dvd _ divides
  have even : p%2=0 := by
    rw [reduction 2 (by decide)]
    dsimp [raw, c]
    rw [Nat.add_mod, Nat.mul_mod 65, Nat.mul_mod 60, Nat.mul_mod 64]
    simp
  have powerFive : b^4%5=1 := by
    dsimp [b]
    rw [← Nat.pow_mul, Nat.mul_comm j 4, Nat.pow_mul, Nat.pow_mod,
      show (8:Nat)^4%5=1 by decide]
    simp
  have productFive : b*raw=64*b^4+5*(13*b*c) := by
    dsimp only [raw]
    rw [Nat.mul_add, Nat.pow_succ b 3, show 65=5*13 by decide]
    ac_rfl
  have divFive : (1+b*p)%5=0 := by
    change (1+b*p)%5=0
    rw [Nat.add_mod, Nat.mul_mod b p 5, reduction 5 (by decide), ← Nat.mul_mod,
      productFive, Nat.add_mul_mod_self_left, Nat.mul_mod, powerFive]
  have cycle : 3^(16*j)%64=1 := by
    rw [Nat.pow_mul, Nat.pow_mod, show (3:Nat)^16%64=1 by decide]
    simp
  have productSixtyFour : 3^j*raw=3900*3^(16*j)+64*(3^j*b^3) := by
    dsimp only [raw, c]
    rw [Nat.mul_add, show 16*j=j+15*j by omega, Nat.pow_add,
      show 3900=65*60 by decide]
    ac_rfl
  have terminal : (3^j*p)%64=60 := by
    rw [Nat.mul_mod (3^j) p 64, reduction 64 (by decide), ← Nat.mul_mod,
      productSixtyFour, Nat.add_mul_mod_self_left, Nat.mul_mod, cycle]
  exact ⟨p,Nat.mod_lt _ (by decide),even,divFive,terminal⟩

/-- Every number of offset-minus-one returns is realized by an entire
progression of even parameters in the hard family. -/
theorem even_hard_merger (j : Nat) :
    ∃ a < 2^(3*j+6), a%2=0 ∧ ∀ k,
      let m := a+2^(3*j+6)*k
      let s := 2*3^m
      let t := 11+3*j
      iterate (mersenne s) (s+t) = iterate (mersenne (s+1)) (s+1+t) ∧
      oddCount (mersenne s) (s+t) = oddCount (mersenne (s+1)) (s+1+t) := by
  obtain ⟨p,pSmall,pEven,divFive,exit⟩ := even_exit_residue j
  let b := 8^j
  let target := (1+b*p)/5
  have width : 2^(3*j+5+1)=b*64 := by
    dsimp [b]
    rw [show 3*j+5+1=3*j+6 by omega, Nat.pow_add, Nat.pow_mul,
      show (2:Nat)^3=8 by decide, show (2:Nat)^6=64 by decide]
  have factor := Nat.mod_add_div (1+b*p) 5
  change (1+b*p)%5=0 at divFive
  rw [divFive, Nat.zero_add] at factor
  change 5*target=1+b*p at factor
  have odd : target%2=1 := by
    have h := congrArg (·%2) factor
    change (5*target)%2=(1+b*p)%2 at h
    rw [Nat.mul_mod 5, Nat.add_mod, Nat.mul_mod b p, pEven] at h
    simpa using h
  have bpos : 0<b := Nat.pow_pos (by decide)
  have tlow : target<b*64 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 5)
    rw [factor, show 5*(b*64)=b*318+b*2 by rw [← Nat.mul_add]; omega]
    have scale := Nat.mul_le_mul_left b (show p≤318 by omega)
    omega
  obtain ⟨a,small,parity,all⟩ := realize_even_crest_progression (3*j+5) target odd
  refine ⟨a,by simpa only [show 3*j+5+1=3*j+6 by omega] using small,parity,?_⟩
  intro k
  dsimp only
  obtain ⟨q,crest,residue⟩ := all k
  rw [width, Nat.mod_eq_of_lt tlow] at residue
  let z := (1+6*q)/(b*64)
  have split : 1+6*q=target+b*64*z := by
    exact (residue ▸ Nat.mod_add_div (1+6*q) (b*64)).symm
  have form : 5*(1+6*q)=1+b*(p+320*z) := by
    rw [split, Nat.mul_add, factor, Nat.mul_add, Nat.add_assoc]
    congr 1
    rw [show 320=5*64 by decide]
    ac_rfl
  have terminal : (3^j*(p+320*z))%64=60 := by
    rw [Nat.mul_add, show 3^j*(320*z)=64*(3^j*(5*z)) by
      rw [show 320=64*5 by decide]; ac_rfl, Nat.add_mul_mod_self_left]
    exact exit
  simp only [show 3*j+5+1=3*j+6 by omega] at crest
  exact mersenne_nine_merger _ q j (p+320*z) crest form terminal

end CollatzMersenneHardRealization
