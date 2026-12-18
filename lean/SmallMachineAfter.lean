import SmallMachineStream

/-!
# Low bits after a long odd run

Every odd input triples x+1 and then halves it, modulo the loss of
one bit of precision. Thus an odd run leaves a predictable low
residue regardless of the wire choices during the run.
-/

namespace SmallMachineAfter
open SmallMachineFiveArithmetic SmallMachinePairCarry

variable {k b c : Nat} {x a : Nat → Nat}

private theorem odd_shift {y m : Nat} (u : Nat) (room : b+m+1 ≤ k)
    (eq : (y+1)%2^(b+m+1) = (c*2^(m+1))%2^(b+m+1)) :
    y%2=1 ∧
      (nextLow (2^k) y u+1)%2^(b+m) = (c*3*2^m)%2^(b+m) := by
  have even := congrArg (·%2) eq
  have d : 2 ∣ 2^(b+m+1) := by rw [Nat.pow_succ']; exact Nat.dvd_mul_right _ _
  dsimp only at even
  rw [Nat.mod_mod_of_dvd _ d, Nat.mod_mod_of_dvd _ d,
      Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left] at even
  have od : y%2=1 := by omega
  have e := shortcut (y/2)
  rw [show 2*(y/2)+1=y by omega] at e
  have ev : 2*(2^k/2)=2^k := by
    rw [show k=(k-1).succ by omega,Nat.pow_succ']; omega
  have shift : 2*(nextLow (2^k) y u+1)%2^k = 3*(y+1)%2^k := by
    rw [nextLow,← Nat.mul_mod_mod 2,← Nat.mod_add_mod,Nat.mod_mod,
      Nat.mod_add_mod,Nat.mul_mod_mod]
    rw [show 2*(rule false y+2^k/2*u+1)=3*(y+1)+2^k*u by
      rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 2 (2^k/2),ev]; omega,
      Nat.add_mul_mod_self_left]
  have r := congrArg (·%2^(b+m+1)) shift
  dsimp only at r
  have dvd := Nat.pow_dvd_pow 2 room
  rw [Nat.mod_mod_of_dvd _ dvd, Nat.mod_mod_of_dvd _ dvd, ← Nat.mul_mod_mod 3,
      eq, Nat.mul_mod_mod, show 3*(c*2^(m+1))=2*(c*3*2^m) by
        rw [Nat.pow_succ]; grind,
      Nat.pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at r
  exact ⟨od,Nat.eq_of_mul_eq_mul_left (by decide : 0<2) r⟩

/-- A run of m odd inputs preserves b bits of the coefficient of 2^m.
Only its low b bits are needed at the entrance. -/
theorem odd_run {t m : Nat} (step : ∀ i, x (i+1)=nextLow (2^k) (x i) (a i))
    (room : b+m≤k)
    (eq : (x t+1)%2^(b+m)=(c*2^m)%2^(b+m)) :
    (∀ i, t≤i → i<t+m → x i%2=1) ∧
    (x (t+m)+1)%2^b=(c*3^m)%2^b := by
  induction m generalizing c t with
  | zero =>
    exact ⟨by intros; omega,by simpa using eq⟩
  | succ m ih =>
    obtain ⟨od,h⟩ := odd_shift (a t) room eq
    rw [← step t] at h
    obtain ⟨os,fin⟩ := ih (by omega) h
    refine ⟨?_,?_⟩
    · intro i lo hi
      by_cases e : i=t
      · rwa [e]
      · exact os i (by omega) (by omega)
    · rw [show t+m.succ=t+1+m by omega,Nat.pow_succ',← Nat.mul_assoc]
      exact fin

theorem after_odd (step : ∀ i, x (i+1)=nextLow (2^k) (x i) (a i))
    (h : b≤k) (eq : x b+1=c*2^(k-b)) :
    (∀ i, b≤i → i<k → x i%2=1) ∧
    (x k+1)%2^b=(c*3^(k-b))%2^b := by
  have r := odd_run (b:=b) (t:=b) (m:=k-b) (c:=c) step (by omega) (by rw [eq])
  rwa [Nat.add_sub_of_le h] at r

end SmallMachineAfter
