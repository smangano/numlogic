import Std

namespace CollatzMersenneHardLift

/-- The exact power of two in the difference from one. -/
theorem exact_power_period (w : Nat) :
    ∃ a : Nat, a%2=1 ∧ 3^(2^(w+1)) = 1+2^(w+3)*a := by
  induction w with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ w ih =>
    obtain ⟨a, odd, power⟩ := ih
    let b := 2^(w+2)*a
    have db : 2^(w+3)*a = 2*b := by
      dsimp [b]
      rw [Nat.pow_succ]
      ac_rfl
    have square : (1+2*b)^2 = 1+4*(b+b*b) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul]
      have product : (2*b)*(2*b)=4*(b*b) := by
        rw [show 4=2*2 by decide]
        ac_rfl
      rw [product]
      omega
    refine ⟨a+b*a, ?_, ?_⟩
    · have beven : b%2=0 := by
        dsimp [b]
        rw [Nat.mul_mod, Nat.pow_mod]
        simp
      rw [Nat.add_mod, Nat.mul_mod, odd, beven]
    · calc
        3^(2^(w+1+1)) = (3^(2^(w+1)))^2 := by rw [Nat.pow_succ 2 (w+1), Nat.pow_mul]
        _ = (1+2*b)^2 := by rw [power, db]
        _ = 1+4*(b+b*b) := square
        _ = 1+2^(w+1+3)*(a+b*a) := by
          rw [show w+1+3=w+2+2 by omega, Nat.pow_add, Nat.mul_add,
            Nat.mul_add, show (2:Nat)^2=4 by decide]
          dsimp [b]
          ac_rfl

private theorem geometric_factor (b k : Nat) (even : b%2=0) :
    ∃ c : Nat, (1+b)^k=1+b*c ∧ c%2=k%2 := by
  induction k with
  | zero => exact ⟨0, by simp, rfl⟩
  | succ k ih =>
    obtain ⟨c, power, parity⟩ := ih
    refine ⟨c+1+b*c, ?_, ?_⟩
    · rw [Nat.pow_succ, power]
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      ac_rfl
    · rw [Nat.add_mod (c+1) (b*c) 2, Nat.mul_mod b c 2, even]
      simp [Nat.add_mod, parity]

private theorem odd_three_pow (k : Nat) : 3^k%2=1 := by
  rw [Nat.pow_mod]
  simp

private theorem power_shift (w k d : Nat) :
    ∃ a : Nat, a%2=d%2 ∧ 3^(k+2^(w+1)*d)=3^k+2^(w+3)*a := by
  obtain ⟨b, bOdd, base⟩ := exact_power_period w
  let p := 2^(w+3)*b
  have pEven : p % 2 = 0 := by
    dsimp [p]
    rw [Nat.mul_mod, Nat.pow_mod]
    simp
  obtain ⟨c, power, cParity⟩ := geometric_factor p d pEven
  refine ⟨3^k*b*c, ?_, ?_⟩
  · rw [Nat.mul_mod, Nat.mul_mod (3^k) b 2, odd_three_pow, bOdd, cParity]
    simp
  · rw [Nat.pow_add, Nat.pow_mul, base]
    change 3^k*(1+p)^d = 3^k+2^(w+3)*(3^k*b*c)
    rw [power, Nat.mul_add, Nat.mul_one]
    dsimp [p]
    ac_rfl

def hardExponent (m : Nat) : Nat := 1+2*3^m

/-- The additive bias is 5 for the even branch and 31 for one plus the
normalized base of the odd branch. -/
def hardDigits (m shift bias : Nat) : Nat :=
  (3^(hardExponent m+shift)+bias)/32

private theorem hard_digits_shift (m w shift bias k : Nat) :
    ∃ a : Nat, a%2=k%2 ∧
      hardDigits (m+2^(w+1)*k) shift bias = hardDigits m shift bias+2^(w+1)*a := by
  obtain ⟨d, dParity, power⟩ := power_shift w m k
  have rstep : hardExponent (m+2^(w+1)*k)+shift =
      (hardExponent m+shift)+2^((w+3)+1)*d := by
    unfold hardExponent
    rw [power, Nat.mul_add, Nat.pow_succ 2 (w+3)]
    have product : 2*(2^(w+3)*d) = (2^(w+3)*2)*d := by ac_rfl
    rw [product]
    ac_rfl
  obtain ⟨a, aParity, next⟩ := power_shift (w+3) (hardExponent m+shift) d
  refine ⟨a,aParity.trans dParity,?_⟩
  unfold hardDigits
  rw [rstep, next, show w+3+3 = 5+(w+1) by omega, Nat.pow_add 2 5 (w+1),
    show (2:Nat)^5=32 by decide, Nat.mul_assoc]
  rw [show 3^(hardExponent m+shift)+32*(2^(w+1)*a)+bias =
    (3^(hardExponent m+shift)+bias)+32*(2^(w+1)*a) by ac_rfl]
  exact Nat.add_mul_div_left _ _ (by decide)

/-- Adding the next bit of the exponent parameter flips exactly the
corresponding bit of the normalized crest. -/
theorem hard_digits_bit_flip (m w shift bias : Nat) :
    ∃ a : Nat, a%2=1 ∧
      hardDigits (m+2^(w+1)) shift bias = hardDigits m shift bias+2^(w+1)*a := by
  simpa using hard_digits_shift m w shift bias 1

theorem hard_digits_period (m w shift bias k : Nat) :
    (hardDigits (m+2^(w+1)*k) shift bias)%(2^(w+1)) =
      (hardDigits m shift bias)%(2^(w+1)) := by
  obtain ⟨a,_,form⟩ := hard_digits_shift m w shift bias k
  rw [form, Nat.add_mul_mod_self_left]

private theorem mod_twice_cases (n p : Nat) (pos : 0 < p) :
    n%(p*2)=n%p ∨ n%(p*2)=n%p+p := by
  let r := n%(p*2)
  have hrem : r%p = n%p := Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p 2)
  have split := Nat.mod_add_div r p
  rw [hrem] at split
  have lt : r < p*2 := Nat.mod_lt _ (Nat.mul_pos pos (by decide))
  have qlt : r/p < 2 := (Nat.div_lt_iff_lt_mul pos).2 (by rwa [Nat.mul_comm])
  have qcases : r/p=0 ∨ r/p=1 := by
    generalize r/p = q at qlt ⊢
    omega
  rcases qcases with qzero | qone
  · left
    simpa only [qzero, Nat.mul_zero, Nat.add_zero] using split.symm
  · right
    simpa only [qone, Nat.mul_one] using split.symm

private theorem choose_bit (n target p a : Nat) (pos : 0 < p)
    (agree : n%p=target%p) (odd : a%2=1) :
    n%(p*2)=target%(p*2) ∨ (n+p*a)%(p*2)=target%(p*2) := by
  have part : (p*a)%(p*2)=p := by rw [Nat.mul_mod_mul_left, odd, Nat.mul_one]
  have lower := Nat.mod_lt n pos
  rcases mod_twice_cases n p pos with nLow | nHigh <;>
    rcases mod_twice_cases target p pos with targetLow | targetHigh
  · exact Or.inl (by rw [nLow, targetLow, agree])
  · right
    rw [Nat.add_mod n (p*a), nLow, part, Nat.mod_eq_of_lt (by omega : n%p+p<p*2),
      targetHigh, agree]
  · right
    rw [Nat.add_mod n (p*a), nHigh, part]
    rw [show n%p+p+p=n%p+(p*2)*1 by rw [Nat.mul_one, Nat.mul_two]; omega]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : n%p<p*2),
      targetLow, agree]
  · exact Or.inl (by rw [nHigh, targetHigh, agree])

/-- Every compatible output prefix occurs at a parameter of the chosen
parity. The witness uses at most the requested number of binary bits. -/
theorem realize_digits (w p shift bias target : Nat) (seed : p<2)
    (parity : (hardDigits p shift bias)%2 = target%2) :
    ∃ m < 2^(w+1), m%2=p ∧
      (hardDigits m shift bias)%(2^(w+1))=target%(2^(w+1)) := by
  induction w with
  | zero =>
      exact ⟨p, seed, Nat.mod_eq_of_lt seed, parity⟩
  | succ w ih =>
      obtain ⟨m, small, mParity, agree⟩ := ih
      obtain ⟨a, odd, flip⟩ := hard_digits_bit_flip m w shift bias
      have positive : 0 < (2:Nat)^(w+1) := Nat.pow_pos (by decide)
      obtain first | second :=
        choose_bit (hardDigits m shift bias) target (2^(w+1)) a positive agree odd
      · refine ⟨m, ?_, mParity, ?_⟩
        · rw [Nat.pow_succ 2 (w+1), Nat.mul_two]
          omega
        · simpa only [Nat.pow_succ 2 (w+1)] using first
      · refine ⟨m+2^(w+1), ?_, ?_, ?_⟩
        · rw [Nat.pow_succ 2 (w+1), Nat.mul_two]
          omega
        · rw [Nat.add_mod, mParity, Nat.pow_mod]
          simpa using Nat.mod_eq_of_lt seed
        · rw [flip, Nat.pow_succ 2 (w+1)]
          exact second

theorem realize_even_base (w target : Nat) (odd : target%2=1) :
    ∃ m < 2^(w+1), m%2=0 ∧
      ((3^hardExponent m+5)/32)%(2^(w+1))=target%(2^(w+1)) := by
  have base : hardDigits 0 0 5 % 2 = 1 := by decide
  simpa [hardDigits] using realize_digits w 0 0 5 target (by decide) (base.trans odd.symm)

theorem realize_shifted_odd_base (w target : Nat) (odd : target%2=1) :
    ∃ m < 2^(w+1), m%2=1 ∧
      ((3^(hardExponent m+1)+31)/32)%(2^(w+1))=(target+1)%(2^(w+1)) := by
  have base : hardDigits 1 1 31 % 2 = 0 := by decide
  have h : (target+1)%2=0 := by omega
  simpa [hardDigits] using realize_digits w 1 1 31 (target+1) (by decide) (base.trans h.symm)

private theorem add_one_mod_cancel (a b p : Nat) (positive : 0<p)
    (same : (a+1)%p=(b+1)%p) : a%p=b%p := by
  have extended : (a+1+(p-1))%p=(b+1+(p-1))%p := by
    rw [Nat.add_mod (a+1), Nat.add_mod (b+1), same]
  rw [show a+1+(p-1)=a+p*1 by omega, show b+1+(p-1)=b+p*1 by omega,
    Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at extended
  exact extended

theorem realize_odd_base (w target : Nat) (odd : target%2=1) :
    ∃ m < 2^(w+1), m%2=1 ∧
      ((3^(hardExponent m+1)-1)/32)%(2^(w+1))=target%(2^(w+1)) := by
  obtain ⟨m, small, parity, same⟩ := realize_shifted_odd_base w target odd
  have pos : 0 < (3:Nat)^(hardExponent m+1) := Nat.pow_pos (by decide)
  rw [show 3^(hardExponent m+1)+31=(3^(hardExponent m+1)-1)+32*1 by omega,
    Nat.add_mul_div_left _ _ (by decide)] at same
  exact ⟨m, small, parity, add_one_mod_cancel _ _ _ (Nat.pow_pos (by decide)) same⟩

theorem power_three_mod_eight (m : Nat) :
    3^m%8 = if m%2=0 then 1 else 3 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    by_cases even : m%2=0
    · have next : (m+1)%2≠0 := by omega
      simp [even, next]
    · have next : (m+1)%2=0 := by omega
      simp [even, next]

private theorem hard_lower_crest_residue (m : Nat) :
    3^(2*3^m)%64 = if m%2=0 then 9 else 25 := by
  have exponent : (2*3^m)%16 = if m%2=0 then 2 else 6 := by
    change (2*3^m)%(2*8) = _
    rw [Nat.mul_mod_mul_left, power_three_mod_eight]
    split <;> decide
  let q := (2*3^m)/16
  have split : 2*3^m=(if m%2=0 then 2 else 6)+16*q := by
    simpa only [exponent, q] using (Nat.mod_add_div (2*3^m) 16).symm
  rw [split, Nat.pow_add, Nat.pow_mul, Nat.mul_mod,
    Nat.pow_mod (3^16) q 64, show (3:Nat)^16%64=1 by decide]
  split <;> simp <;> decide

/-- Connect the modular digit lift with the affine normalization in the
even parameter branch. -/
theorem even_parameter_normalization (m : Nat) (even : m%2=0) :
    ∃ q, 3^(2*3^m)=9+64*q ∧ hardDigits m 0 5=1+6*q := by
  let q := (3^(2*3^m))/64
  have rem := hard_lower_crest_residue m
  rw [if_pos even] at rem
  have form : 3^(2*3^m)=9+64*q := (rem ▸ Nat.mod_add_div (3^(2*3^m)) 64).symm
  refine ⟨q,form,?_⟩
  unfold hardDigits hardExponent
  rw [Nat.add_zero, Nat.add_comm 1 (2*3^m), Nat.pow_succ, form,
    show (9+64*q)*3+5=32+32*(6*q) by omega, Nat.add_mul_div_left _ _ (by decide)]

/-- Connect the modular digit lift with one plus the adjacent base in the
odd parameter branch. -/
theorem odd_parameter_normalization (m : Nat) (odd : m%2=1) :
    ∃ q, 3^(2*3^m)=25+64*q ∧ hardDigits m 1 31=8+18*q := by
  let q := (3^(2*3^m))/64
  have rem := hard_lower_crest_residue m
  rw [if_neg (by omega : m%2≠0)] at rem
  have form : 3^(2*3^m)=25+64*q := (rem ▸ Nat.mod_add_div (3^(2*3^m)) 64).symm
  refine ⟨q,form,?_⟩
  unfold hardDigits hardExponent
  rw [show 1+2*3^m+1=(2*3^m)+2 by omega, Nat.pow_add 3 (2*3^m) 2, form,
    show (3:Nat)^2=9 by decide, show (25+64*q)*9+31=256+32*(18*q) by omega,
    Nat.add_mul_div_left _ _ (by decide)]

private theorem parameter_parity (m w k : Nat) : (m+2^(w+1)*k)%2=m%2 := by
  have even : (2:Nat)^(w+1)%2=0 := Nat.two_pow_mod_two_eq_zero.mpr (by omega)
  rw [Nat.add_mod, Nat.mul_mod, even]
  simp

theorem realize_even_crest_progression (w target : Nat) (odd : target%2=1) :
    ∃ a < 2^(w+1), a%2=0 ∧ ∀ k,
      ∃ q, 3^(2*3^(a+2^(w+1)*k))=9+64*q ∧ (1+6*q)%(2^(w+1))=target%(2^(w+1)) := by
  obtain ⟨a, small, parity, base⟩ := realize_even_base w target odd
  refine ⟨a,small,parity,?_⟩
  intro k
  have even : (a+2^(w+1)*k)%2=0 := (parameter_parity _ _ _).trans parity
  obtain ⟨q, crest, digits⟩ := even_parameter_normalization _ even
  refine ⟨q,crest,?_⟩
  rw [← digits, hard_digits_period]
  simpa [hardDigits] using base

theorem realize_odd_crest_progression (w target : Nat) (odd : target%2=1) :
    ∃ a < 2^(w+1), a%2=1 ∧ ∀ k,
      ∃ q, 3^(2*3^(a+2^(w+1)*k))=25+64*q ∧ (7+18*q)%(2^(w+1))=target%(2^(w+1)) := by
  obtain ⟨a, small, parity, base⟩ := realize_shifted_odd_base w target odd
  refine ⟨a,small,parity,?_⟩
  intro k
  have mOdd : (a+2^(w+1)*k)%2=1 := (parameter_parity _ _ _).trans parity
  obtain ⟨q, crest, digits⟩ := odd_parameter_normalization _ mOdd
  refine ⟨q,crest,add_one_mod_cancel _ _ _ (Nat.pow_pos (by decide)) ?_⟩
  rw [show 7+18*q+1=8+18*q by omega, ← digits, hard_digits_period]
  simpa [hardDigits] using base

/-- Arbitrarily large even parameters shadow the negative crest -38
through any prescribed binary precision of at least six bits. -/
theorem even_hard_negative_anchor (w lower : Nat) :
    ∃ m > lower, m%2=0 ∧ ∃ q, 3^hardExponent m+37=2^(w+6)*q := by
  let p := (2:Nat)^(w+1)
  have pos : 0<p := Nat.pow_pos (by decide)
  have pEven : p%2=0 := Nat.two_pow_mod_two_eq_zero.mpr (by omega)
  have targetOdd : (p-1)%2=1 := by omega
  obtain ⟨a, _, aEven, base⟩ := realize_even_base w (p-1) targetOdd
  let m := a+p*(lower+1)
  have gt : lower < m := by
    have bound := Nat.le_mul_of_pos_left (lower+1) pos
    dsimp [m]
    omega
  have even : m%2=0 := by
    dsimp [m]
    rw [Nat.add_mod, Nat.mul_mod, pEven, aEven]
    simp
  have residue : (hardDigits m 0 5)%p=p-1 := by
    dsimp only [m, p]
    rw [hard_digits_period]
    change ((3^hardExponent a+5)/32)%p=p-1
    rw [base, Nat.mod_eq_of_lt (by omega : p-1<p)]
  obtain ⟨c, form, digit⟩ := even_parameter_normalization m even
  have numerator : 3^hardExponent m+37=32*(hardDigits m 0 5+1) := by
    unfold hardExponent
    rw [Nat.add_comm 1 (2*3^m), Nat.pow_succ, form, digit]
    omega
  let q := (hardDigits m 0 5)/p+1
  have quotient : hardDigits m 0 5+1=p*q := by
    have split := Nat.mod_add_div (hardDigits m 0 5) p
    rw [residue] at split
    dsimp only [q]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨m,gt,even,q,?_⟩
  rw [numerator, quotient, ← Nat.mul_assoc]
  congr 1
  dsimp [p]
  rw [show 32=(2:Nat)^5 by decide, ← Nat.pow_add, show 5+(w+1)=w+6 by omega]

end CollatzMersenneHardLift
