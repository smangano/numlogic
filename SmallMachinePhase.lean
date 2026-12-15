import SmallMachineSpacing

/-!
# A common transition at successive widths

At width k read between two consecutive middle values m,n while all
pair starts are even. At width k+1 read between two consecutive starts
m,n while all middle values are even. On cycles the two descriptions
coincide. The condition T(m) = 2n mod Q is common to both.
-/
namespace SmallMachinePhase
open SmallMachinePairCarry SmallMachineSpacing SmallMachineFiveArithmetic

variable {Q m n : Nat}

def Link (Q m n : Nat) : Prop := m<Q ∧ n<Q ∧ rule false m%Q=2*n%Q

/-- From one middle value to the next at modulus Q. -/
def Left (Q m n : Nat) : Prop :=
  let x := nextLow Q m 0
  m<Q ∧ x%2=0 ∧ ∃ a, a<2 ∧ (a≠0 ∨ delta Q x=false) ∧ nextLow Q x a=n

/-- From one start to the next at modulus 2Q. -/
def Right (Q m n : Nat) : Prop :=
  m<2*Q ∧ ∃ a, a<2 ∧ (a≠0 ∨ delta (2*Q) m=false) ∧
    nextLow (2*Q) m a%2=0 ∧ pair (2*Q) m a=n

private theorem wrap {x : Nat} (b : x<2*Q) :
    x%Q=x ∨ x%Q+Q=x := by
  by_cases h : x<Q
  · exact .inl (Nat.mod_eq_of_lt h)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    right; omega

private theorem odd (o : m%2=1) : 2*rule false m=3*m+1 := by
  have h := shortcut (m/2)
  rw [show 2*(m/2)+1=m by omega] at h
  omega

private theorem bound (lt : m<Q) : rule false m<2*Q := by
  rcases Nat.mod_two_eq_zero_or_one m with e|o
  · rw [rule,if_pos e]; omega
  · have := odd o; omega

theorem left (even : Q%2=0) : Left Q m n ↔ Link Q m n := by
  simp only [Left,Link,nextLow,Nat.mul_zero,Nat.add_zero]
  constructor
  · rintro ⟨lt,e,a,ba,_,rfl⟩
    have h := Nat.mod_lt (rule false m) (show 0<Q by omega)
    rw [rule,if_pos e,Nat.mod_eq_of_lt (by
        rcases show a=0 ∨ a=1 by omega with rfl|rfl <;> simp <;> omega)]
    rcases show a=0 ∨ a=1 by omega with rfl|rfl
    · simp only [Nat.mul_zero,Nat.add_zero]
      rw [show 2*(rule false m%Q/2)=rule false m%Q by omega,Nat.mod_mod]
      omega
    · simp only [Nat.mul_one]
      rw [show 2*(rule false m%Q/2+Q/2)=rule false m%Q+Q by omega,
        Nat.add_mod_right,Nat.mod_mod]
      omega
  · rintro ⟨lt,ln,t⟩
    have h := wrap (Q:=Q) (x:=2*n) (by omega)
    have e : rule false m%Q%2=0 := by omega
    refine ⟨lt,e,?_⟩
    rw [show rule false (rule false m%Q)=(rule false m%Q)/2 by rw [rule,if_pos e]]
    rcases h with h|h
    · exact ⟨0,by decide,.inr (by simp [delta,e]),by
        rw [Nat.mul_zero,Nat.add_zero,show rule false m%Q/2=n by omega,Nat.mod_eq_of_lt ln]⟩
    · exact ⟨1,by decide,.inl (by decide),by
        rw [Nat.mul_one,show rule false m%Q/2+Q/2=n by omega,Nat.mod_eq_of_lt ln]⟩

theorem output (h : Right Q m n) :
    n<Q ∧ rule false m%Q=2*n%Q := by
  obtain ⟨lt,a,ba,_,e,rfl⟩ := h
  let x := nextLow (2*Q) m a
  have hx : x<2*Q := Nat.mod_lt _ (by omega)
  have he : x%2=0 := e
  have ex : x%Q=rule false m%Q := by
    unfold x nextLow
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left Q 2),
        Nat.mul_div_cancel_left _ (by decide),Nat.add_mul_mod_self_left]
  change nextLow (2*Q) x 0<Q ∧ rule false m%Q=2*nextLow (2*Q) x 0%Q
  rw [nextLow,rule,if_pos he,Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega),
      show 2*(x/2)=x by omega,ex]
  exact ⟨by omega,rfl⟩

theorem right (lm : m<Q) : Right Q m n ↔ Link Q m n := by
  refine ⟨fun h => ⟨lm,output h⟩,?_⟩
  rintro ⟨_,ln,e⟩
  have u := wrap (bound lm)
  have v := wrap (Q:=Q) (x:=2*n) (by omega)
  have cases : rule false m=2*n ∨ rule false m+Q=2*n ∨ rule false m=2*n+Q := by omega
  obtain ⟨a,ba,eq⟩ : ∃ a, a<2 ∧ nextLow (2*Q) m a=2*n := by
    simp only [nextLow,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    rcases cases with h|h|h
    · exact ⟨0,by decide,by rw [Nat.mul_zero,Nat.add_zero,h,Nat.mod_eq_of_lt (by omega)]⟩
    · exact ⟨1,by decide,by rw [Nat.mul_one,h,Nat.mod_eq_of_lt (by omega)]⟩
    · exact ⟨1,by decide,by rw [Nat.mul_one,show rule false m+Q=2*n+2*Q by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]⟩
  refine ⟨by omega,a,ba,.inr (by simp only [delta,decide_eq_false_iff_not]; omega),?_,?_⟩
  · rw [eq]; omega
  · rw [pair,eq,nextLow,rule,if_pos (by omega),Nat.mul_zero,Nat.add_zero,
      Nat.mul_div_cancel_left _ (by decide),Nat.mod_eq_of_lt (by omega)]

/-- For the same periodic word of values, the small-width middle
description and the large-width start description are equivalent.
No minimal-period hypothesis is needed. -/
theorem adjacent (even : Q%2=0) (x : Nat → Nat) {l : Nat} (pos : 0<l)
    (per : ∀ i, x (i+l)=x i) :
    (∀ i, Left Q (x i) (x (i+1))) ↔ (∀ i, Right Q (x i) (x (i+1))) := by
  constructor
  · intro h i
    have t := (left even).mp (h i)
    exact (right t.1).mpr t
  · intro h i
    have small := (output (h (i+l-1))).1
    rw [Nat.sub_add_cancel (by omega),per] at small
    exact (left even).mpr ((right small).mp (h i))

/-- When k is even, Q=2^k is 1 modulo 3. No nonzero common
state can go to zero without leaving this restricted relation. -/
theorem barrier (mod3 : Q%3=1) (h : Link Q m 0) : m=0 := by
  obtain ⟨lt,_,eq⟩ := h
  simp only [Nat.mul_zero,Nat.zero_mod] at eq
  have b := wrap (bound lt)
  rcases Nat.mod_two_eq_zero_or_one m with e|o
  · rw [rule,if_pos e] at b eq
    omega
  · have := odd o
    omega

theorem even_power (r : Nat) : 2^(2*r)%3=1 := by
  rw [Nat.pow_mul,Nat.pow_mod,show 2^2%3=1 by decide,Nat.one_pow]

end SmallMachinePhase
