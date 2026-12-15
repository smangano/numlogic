import SmallMachineLaunch

/-!
# A deterministic run of 1110 blocks

In the two-tick graph choose control 1 at every pair. This choice
always satisfies the first carry guard. The exact power of two in
11x+19 determines how many complete copies of 1110 occur before
the next entrance is even, provided the switch is sufficiently far up.
-/

namespace SmallMachineBurst
open SmallMachinePairCarry SmallMachineFiveArithmetic SmallMachineReturns

/-- n blocks of 1110 with control 1 at both pair entrances. -/
inductive Bursts (Q : Nat) : Nat → Nat → Nat → Prop
  | nil (x : Nat) : Bursts Q x x 0
  | cons {x m z w v y n : Nat}
      (lt : x<Q) (lz : z<Q)
      (h₁ : nextLow Q x 1 = m) (h₂ : nextLow Q m 0 = z)
      (h₃ : nextLow Q z 1 = w) (h₄ : nextLow Q w 0 = v)
      (px : x%2=1) (pm : m%2=1) (pz : z%2=1) (pw : w%2=0)
      (tail : Bursts Q v y n) : Bursts Q x y (n+1)

theorem Bursts.path {Q x y n : Nat} (h : Bursts Q x y n) :
    Path Q x y (n : Int) := by
  induction h with
  | nil => exact .nil _
  | @cons x m z w v y n lt lz h₁ h₂ h₃ h₄ px pm pz pw _ ih =>
    have a : Path Q x z 1 := edge lt (by decide) (Or.inl (by decide))
      h₁ h₂ (by simp [weight,px,pm])
    have b : Path Q z v 0 := edge lz (by decide) (Or.inl (by decide))
      h₃ h₄ (by simp [weight,pz,pw])
    rw [show ((n+1 : Nat) : Int)=1+(0+(n : Int)) by omega]
    exact a.append (b.append ih)

private def Exact (x n : Nat) := x % 2^(n+1) = 2^n

private theorem Exact.even {x n : Nat} (h : Exact x (n+1)) : x%2=0 := by
  unfold Exact at h
  have e := congrArg (·%2) h
  have d : 2 ∣ 2^(n+1+1) := by rw [Nat.pow_succ']; exact Nat.dvd_mul_right _ _
  dsimp only at e
  rw [Nat.mod_mod_of_dvd _ d,Nat.pow_succ',Nat.mul_mod_right] at e
  exact e

private theorem halve {x y k n d : Nat} (room : n+1<k)
    (h : Exact x (n+1)) (odd : d%2=1)
    (eq : (2*y)%2^k=(d*x)%2^k) : Exact y n := by
  have dvd := Nat.pow_dvd_pow 2 (show n+1+1≤k by omega)
  have e := congrArg (·%2^(n+1+1)) eq
  dsimp only at e
  rw [Nat.mod_mod_of_dvd _ dvd,Nat.mod_mod_of_dvd _ dvd,← Nat.mul_mod_mod d,
      show x%2^(n+1+1)=2^(n+1) from h, Nat.pow_succ',Nat.mul_mod_mul_left,
      Nat.mul_mod_mul_right,odd,Nat.one_mul] at e
  have aux : 2*(y%2^(n+1))=2*2^n := e.trans Nat.pow_succ'
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) aux

/-- A control disappears modulo Q after doubling. -/
private theorem shift {x k n c d a : Nat} (room : n+1<k)
    (h : Exact (11*x+c) (n+1)) (odd : d%2=1) {b : Nat}
    (eq : 2*(11*rule false x+b)=d*(11*x+c)) :
    Exact (11*nextLow (2^k) x a+b) n := by
  have ev : 2*(2^k/2)=2^k := by
    rw [show k=(k-1).succ by omega,Nat.pow_succ']; omega
  apply halve room h odd
  have m : 2*(11*nextLow (2^k) x a+b)%2^k =
      2*(11*(rule false x+2^k/2*a)+b)%2^k := by
    rw [nextLow,← Nat.mul_mod_mod 2,← Nat.mod_add_mod,Nat.mul_mod_mod 11,
        Nat.mod_add_mod,Nat.mul_mod_mod]
  rw [m,show 2*(11*(rule false x+2^k/2*a)+b) =
    2*(11*rule false x+b)+2^k*(11*a) by grind,Nat.add_mul_mod_self_left,eq]

private theorem odd_step {x k n c b : Nat} (a : Nat) (room : n+1<k)
    (h : Exact (11*x+c) (n+1)) (co : c%2=1) (cb : 11+2*b=3*c) :
    x%2=1 ∧ Exact (11*nextLow (2^k) x a+b) n := by
  have he := h.even
  have hx : x%2=1 := by omega
  refine ⟨hx,shift room h (by decide : 3%2=1) ?_⟩
  have e := shortcut (x/2)
  rw [show 2*(x/2)+1=x by omega] at e
  omega

private theorem even_step {x k n : Nat} (room : n+1<k)
    (h : Exact (11*x+38) (n+1)) :
    x%2=0 ∧ Exact (11*nextLow (2^k) x 0+19) n := by
  have he := h.even
  have hx : x%2=0 := by omega
  refine ⟨hx,shift room h (by decide : 1%2=1) ?_⟩
  rw [rule,if_pos hx]
  omega

private theorem repeat_blocks {x k n : Nat} (lt : x<2^k) (room : 4*n<k)
    (h : Exact (11*x+19) (4*n)) :
    ∃ y<2^k, Bursts (2^k) x y n ∧ y%2=0 := by
  induction n generalizing x with
  | zero =>
    simp only [Exact,Nat.mul_zero,Nat.zero_add,Nat.pow_one,Nat.pow_zero] at h
    exact ⟨x,lt,.nil _,by omega⟩
  | succ n ih =>
    rw [Nat.mul_succ] at h
    obtain ⟨px,h'⟩ := odd_step (k:=k) (n:=4*n+3) (b:=23) 1 room h (by decide) (by decide)
    obtain ⟨pm,h''⟩ := odd_step (k:=k) (n:=4*n+2) (b:=29) 0 (by omega) h' (by decide) (by decide)
    obtain ⟨pz,h'''⟩ := odd_step (k:=k) (n:=4*n+1) (b:=38) 1 (by omega) h'' (by decide) (by decide)
    obtain ⟨pw,h₀⟩ := even_step (k:=k) (n:=4*n) (by omega) h'''
    have pos : 0 < 2^k := Nat.pow_pos (by decide)
    obtain ⟨y,ly,tail,ey⟩ := ih (Nat.mod_lt _ pos) (by omega) h₀
    exact ⟨y,ly,.cons lt (Nat.mod_lt _ pos) rfl rfl rfl rfl px pm pz pw tail,ey⟩

theorem burst {x k n : Nat} (lt : x<2^k) (room : 4*n<k)
    (exactness : ∃ b : Nat, 11*x+19 = 2^(4*n)*(2*b+1)) :
    ∃ y<2^k, Bursts (2^k) x y n ∧ y%2=0 := by
  apply repeat_blocks lt room
  obtain ⟨b,h⟩ := exactness
  rw [Exact,h,Nat.pow_succ,Nat.mul_mod_mul_left,show (2*b+1)%2=1 by omega,Nat.mul_one]

end SmallMachineBurst
