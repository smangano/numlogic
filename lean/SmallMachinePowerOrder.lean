import SmallMachineDelayed

/-!
# Detecting the exponent of three from low bits

An odd factor cannot mask a change in the exponent modulo the order of
three.  We lift the valuation one bit at a time by squaring.
-/
namespace SmallMachinePowerOrder

private theorem smaller {x y m n : Nat} (d : m ∣ n)
    (h : x%n=y%n) : x%m=y%m := by
  rw [← Nat.mod_mod_of_dvd x d, ← Nat.mod_mod_of_dvd y d, h]

/-- Taking the n-th power preserves the parity of the quotient
after removing one and dividing by the even modulus, up to n. -/
private theorem expand {M a : Nat} (hm : M%2=0) (ha : a%2=1) (n : Nat) :
    ∃ z, (1+M*a)^n=1+M*z ∧ z%2=n%2 := by
  induction n with
  | zero => exact ⟨0,by simp, rfl⟩
  | succ n ih =>
    obtain ⟨z,hz,pz⟩ := ih
    refine ⟨z+a+M*(z*a),?_,?_⟩
    · rw [Nat.pow_succ, hz]
      grind
    · rw [Nat.add_mod, Nat.mul_mod M, hm, Nat.add_mod z a, pz, ha]
      omega

/-- Cancellation of the odd factors uses only parity. -/
private theorem even {M a u n : Nat} (hp : 0<M) (hm : M%2=0)
    (ha : a%2=1) (hu : u%2=1)
    (h : ((1+M*a)^n*u)%(M*2)=u%(M*2)) : 2 ∣ n := by
  obtain ⟨z,hz,pz⟩ := expand hm ha n
  rw [hz,Nat.add_mul, Nat.one_mul,Nat.mul_assoc] at h
  obtain ⟨i,j,hij⟩ := Nat.mod_eq_mod_iff.mp h
  have h' : M*(z*u+i*2)=M*(j*2) := by
    rw [Nat.mul_add, Nat.mul_left_comm M i,
      Nat.mul_left_comm M j]
    omega
  have e := Nat.eq_of_mul_eq_mul_left hp h'
  have ez : (z*u)%2=0 := by omega
  rw [Nat.mul_mod,hu,pz] at ez
  apply Nat.dvd_of_mod_eq_zero
  simpa using ez

private theorem liftBits (bits : Nat) {m a n u : Nat} (hp : 0<m)
    (ha : a%2=1) (hu : u%2=1)
    (h : ((1+4*m*a)^n*u)%(4*m*2^bits)=u%(4*m*2^bits)) :
    2^bits ∣ n := by
  induction bits generalizing m a n with
  | zero => simp
  | succ j ih =>
    have e := smaller (show 4*m*2 ∣ 4*m*2^(j+1) from
      Nat.mul_dvd_mul_left (4*m) (Nat.pow_dvd_pow 2 (by omega : 1≤j+1))) h
    obtain ⟨k,hk⟩ := even (by omega) (by omega) ha hu e
    have sq : (1+4*m*a)^2 = 1+4*(2*m)*(a+2*m*(a*a)) := by
      rw [Nat.pow_two]
      grind
    rw [hk,Nat.pow_mul,sq,Nat.pow_succ',← Nat.mul_assoc (4*m),
      show 4*m*2=4*(2*m) by omega] at h
    have aa : (a+2*m*(a*a))%2=1 := by
      rw [Nat.mul_assoc 2 m, Nat.add_mul_mod_self_left, ha]
    rw [hk,Nat.pow_succ']
    exact Nat.mul_dvd_mul_left 2 (ih (by omega) aa h)

private theorem period {n u d : Nat} (hd : 2≤d) (hu : u%2=1)
    (h : (3^n*u)%4^d=u%4^d) : 4^(d-1) ∣ n := by
  have h4 := smaller (show 4 ∣ 4^d from
    Nat.pow_dvd_pow 4 (by omega : 1≤d)) h
  have h2 : 2 ∣ n := even (M:=2) (a:=1) (by decide) rfl rfl hu h4
  obtain ⟨k,hk⟩ := h2
  let bits := 2*d-3
  have big : 4^d = 4*2*2^bits := by
    calc
      4^d = 2^(2*d) := (Nat.pow_mul 2 2 d).symm
      _ = 2^(3+bits) := by rw [show 2*d=3+bits by unfold bits; omega]
      _ = _ := Nat.pow_add 2 3 bits
  have small : 4^(d-1)=2*2^bits := by
    calc
      4^(d-1) = 2^(2*(d-1)) := (Nat.pow_mul 2 2 (d-1)).symm
      _ = 2^(1+bits) := by rw [show 2*(d-1)=1+bits by unfold bits; omega]
      _ = _ := Nat.pow_add 2 1 bits
  rw [hk,Nat.pow_mul,big] at h
  rw [small,hk]
  exact Nat.mul_dvd_mul_left 2 (liftBits bits (m:=2) (a:=1) (by decide) rfl hu h)

private theorem ordered {s t u d : Nat} (hd : 2 ≤ d) (hu : u%2=1)
    (eq : (3^s*u)%4^d=(3^t*u)%4^d) (le : t≤s) :
    s % (4^(d-1))=t % (4^(d-1)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
  have hodd : (3^t*u)%2=1 := by
    rw [Nat.mul_mod,Nat.pow_mod,hu]
    simp
  rw [Nat.add_comm t n,Nat.pow_add,Nat.mul_assoc] at eq
  obtain ⟨k,rfl⟩ := period hd hodd eq
  exact Nat.add_mul_mod_self_left _ _ _

/-- Low $2d$ bits of an odd multiple of a power of three determine
the exponent modulo $4^{d-1}$. -/
theorem lock {s t u d : Nat} (hd : 2 ≤ d) (hu : u%2=1)
    (eq : (3^s*u)%4^d=(3^t*u)%4^d) :
    s % (4^(d-1))=t % (4^(d-1)) := by
  rcases Nat.le_total s t with h|h
  · exact (ordered hd hu eq.symm h).symm
  · exact ordered hd hu eq h

end SmallMachinePowerOrder
