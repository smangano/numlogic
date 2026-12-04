import CollatzRunDescent

namespace CollatzMersenneShells

open CollatzDescent CollatzRunDescent

/-- Six initial post-crest steps put both gap-four orbits in one affine pair.
The input `a` is the quotient in `3^(r-4) = 19 + 64*a`. -/
theorem initial_pair (a : Nat) :
    iterate (19+64*a-1) 6 = 2+(24+81*a) ∧
    iterate (81*(19+64*a)-1) 6 = 2+27*(24+81*a) := by
  constructor
  · have h := iterate_add_pow_mul 18 a 6
    change iterate (18+64*a) 6 = 26+81*a at h
    rw [show 19+64*a-1=18+64*a by omega, h]
    omega
  · have h := iterate_add_pow_mul 2 (24+81*a) 6
    change iterate (2+64*(24+81*a)) 6 = 2+27*(24+81*a) at h
    rw [show 81*(19+64*a)-1=2+64*(24+81*a) by omega, h]

private theorem cycle_count (a j : Nat) (returns : iterate a 2=a)
    (odds : oddCount a 2=1) :
    iterate a (2*j)=a ∧ oddCount a (2*j)=j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1)=2+2*j by omega, iterate_add_steps, oddCount_add_steps,
      returns, odds, ih.1, ih.2]
    omega

theorem cycle_lift (a j q : Nat) (returns : iterate a 2=a) (odds : oddCount a 2=1) :
    iterate (a+2^(2*j)*q) (2*j) = a+3^j*q := by
  rw [iterate_add_pow_mul, (cycle_count a j returns odds).1, (cycle_count a j returns odds).2]

/-- Five initial steps put the odd shell at the phase of the cycle based at one.
The input is the quotient in `3^(r-4)=19+32*a`. -/
theorem initial_pair_odd (a : Nat) :
    iterate (19+32*a-1) 5 = 1+(16+27*a) ∧
    iterate (81*(19+32*a)-1) 5 = 1+27*(16+27*a) := by
  constructor
  · have h := iterate_add_pow_mul 18 a 5
    change iterate (18+32*a) 5 = 17+27*a at h
    rw [show 19+32*a-1=18+32*a by omega, h]
    omega
  · have h := iterate_add_pow_mul 2 (48+81*a) 5
    change iterate (2+32*(48+81*a)) 5 = 1+9*(48+81*a) at h
    rw [show 81*(19+32*a)-1=2+32*(48+81*a) by omega, h]
    omega

/-- Post-prefix words of length nine for odd valuation shells. -/
theorem odd_shell_exit (q : Nat) :
    iterate (1+(237+512*q)) 9 = iterate (1+27*(237+512*q)) 9 := by
  have lower := iterate_add_pow_mul 238 q 9
  change iterate (238+512*q) 9 = 38+81*q at lower
  have upper := iterate_add_pow_mul 6400 (27*q) 9
  change iterate (6400+512*(27*q)) 9 = 38+3*(27*q) at upper
  rw [show 1+(237+512*q)=238+512*q by omega, lower,
    show 1+27*(237+512*q)=6400+512*(27*q) by omega, upper]
  omega

/-- Post-prefix words of length eleven for even valuation shells. -/
theorem even_shell_exit (q : Nat) :
    iterate (2+(1833+2048*q)) 11 = iterate (2+27*(1833+2048*q)) 11 := by
  have lower := iterate_add_pow_mul 1835 q 11
  change iterate (1835+2048*q) 11 = 218+243*q at lower
  have upper := iterate_add_pow_mul 49493 (27*q) 11
  change iterate (49493+2048*(27*q)) 11 = 218+9*(27*q) at upper
  rw [show 2+(1833+2048*q)=1835+2048*q by omega, lower,
    show 2+27*(1833+2048*q)=49493+2048*(27*q) by omega, upper]
  omega

/-- The odd-shell words merge after five initial steps, a variable
number of common two-step blocks, and nine final steps. -/
theorem merge_odd_shell (a j q z : Nat)
    (factor : 16+27*a=2^(2*j)*q)
    (residue : 3^j*q=237+512*z) :
    iterate (19+32*a-1) (5+2*j+9) =
      iterate (81*(19+32*a)-1) (5+2*j+9) := by
  obtain ⟨low,high⟩ := initial_pair_odd a
  have h1 : iterate (19+32*a-1) (5+2*j) = 1+3^j*q := by
    rw [iterate_add_steps, low, factor, cycle_lift 1 j q (by decide) (by decide)]
  have h2 : iterate (81*(19+32*a)-1) (5+2*j) = 1+27*(3^j*q) := by
    rw [iterate_add_steps, high, factor, Nat.mul_left_comm 27 (2^(2*j)),
      cycle_lift 1 j (27*q) (by decide) (by decide), Nat.mul_left_comm (3^j) 27]
  rw [iterate_add_steps, iterate_add_steps (81*(19+32*a)-1), h1, h2, residue]
  exact odd_shell_exit z

/-- The corresponding even-shell equality uses eleven further steps. -/
theorem merge_even_shell (a j q z : Nat)
    (factor : 24+81*a=2^(2*j)*q)
    (residue : 3^j*q=1833+2048*z) :
    iterate (19+64*a-1) (6+2*j+11) =
      iterate (81*(19+64*a)-1) (6+2*j+11) := by
  obtain ⟨low,high⟩ := initial_pair a
  have h1 : iterate (19+64*a-1) (6+2*j) = 2+3^j*q := by
    rw [iterate_add_steps, low, factor, cycle_lift 2 j q (by decide) (by decide)]
  have h2 : iterate (81*(19+64*a)-1) (6+2*j) = 2+27*(3^j*q) := by
    rw [iterate_add_steps, high, factor, Nat.mul_left_comm 27 (2^(2*j)),
      cycle_lift 2 j (27*q) (by decide) (by decide),
      Nat.mul_left_comm (3^j) 27]
  rw [iterate_add_steps, iterate_add_steps (81*(19+64*a)-1), h1, h2, residue]
  exact even_shell_exit z

private theorem crest (r : Nat) : iterate (2^r-1) r = 3^r-1 := by
  simpa using iterate_two_pow_mul_sub_one 1 r (by decide)

private theorem crest_ratio (r : Nat) (hr : 5≤r) :
    3^r = 81*3^(r-4) := by
  change 3^r = 3^4*3^(r-4)
  rw [← Nat.pow_add, Nat.add_sub_of_le (by omega : 4≤r)]

private theorem three_factor (r : Nat) (hr : 5≤r) :
    3^(r-1) = 27*3^(r-4) := by
  change 3^(r-1) = 3^3*3^(r-4)
  rw [← Nat.pow_add, show 3+(r-4)=r-1 by omega]

/-- Take `N = 2*j+3`. The quotient is `(3^(r-1)-1)/2^(N+2)`. -/
theorem odd_shell_mersenne (r j q z : Nat) (hr : 5≤r)
    (valuation : 3^(r-1)-1 = 2^(5+2*j)*q)
    (residue : 3^j*q = 237+512*z) :
    let t := 5+2*j+9
    iterate (2^r-1) (r+t) = iterate (2^(r-4)-1) (r-4+t) := by
  let p := 3^(r-4)
  let a := p/32
  have hp := Nat.mod_add_div p 32
  have hrem : p%32<32 := Nat.mod_lt _ (by decide)
  have pos : 0<(3:Nat)^(r-1) := Nat.pow_pos (by decide)
  have eq : 27*p = 1+32*(2^(2*j)*q) := by
    rw [← three_factor r hr, Nat.pow_add, Nat.mul_assoc] at *
    omega
  have rem : p%32=19 := by omega
  have pEq : p=19+32*a := by rw [rem] at hp; exact hp.symm
  have fac : 16+27*a=2^(2*j)*q := by rw [pEq,Nat.mul_add] at eq; omega
  change iterate (2^r-1) (r+(5+2*j+9)) =
    iterate (2^(r-4)-1) (r-4+(5+2*j+9))
  rw [iterate_add_steps, iterate_add_steps (2^(r-4)-1), crest, crest, crest_ratio r hr]
  change iterate (81*p-1) _ = iterate (p-1) _
  rw [pEq]
  exact (merge_odd_shell a j q z fac residue).symm

/-- Take `N = 2*j+4`. The quotient is `(3^(r-1)-1)/2^(N+2)`. -/
theorem even_shell_mersenne (r j q z : Nat) (hr : 5≤r)
    (valuation : 3^(r-1)-1 = 2^(6+2*j)*q)
    (residue : 3^(j+1)*q = 1833+2048*z) :
    let t := 6+2*j+11
    iterate (2^r-1) (r+t) = iterate (2^(r-4)-1) (r-4+t) := by
  let p := 3^(r-4)
  let a := p/64
  have hp := Nat.mod_add_div p 64
  have hrem : p%64<64 := Nat.mod_lt _ (by decide)
  have pos : 0<(3:Nat)^(r-1) := Nat.pow_pos (by decide)
  have eq : 27*p = 1+64*(2^(2*j)*q) := by
    rw [← three_factor r hr, Nat.pow_add, Nat.mul_assoc] at *
    omega
  have rem : p%64=19 := by omega
  have pEq : p=19+64*a := by rw [rem] at hp; exact hp.symm
  have fac1 : 8+27*a=2^(2*j)*q := by rw [pEq,Nat.mul_add] at eq; omega
  have fac : 24+81*a=2^(2*j)*(3*q) := by
    rw [Nat.mul_left_comm (2^(2*j)) 3, ← fac1, Nat.mul_add]
    omega
  have res : 3^j*(3*q)=1833+2048*z := by rw [← Nat.mul_assoc, ← Nat.pow_succ, residue]
  change iterate (2^r-1) (r+(6+2*j+11)) =
    iterate (2^(r-4)-1) (r-4+(6+2*j+11))
  rw [iterate_add_steps, iterate_add_steps (2^(r-4)-1), crest, crest, crest_ratio r hr]
  change iterate (81*p-1) _ = iterate (p-1) _
  rw [pEq]
  exact (merge_even_shell a j (3*q) z fac res).symm

end CollatzMersenneShells
