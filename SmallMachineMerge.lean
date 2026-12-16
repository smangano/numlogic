import SmallMachineReturnFork

/-!
# A forbidden merger after four 01 pairs

At k ≡ 12 (mod 18) two histories cannot have the shared sequence of
pair parities 01,01,01,01 and then meet via 00 on one side and 01 on
the other. The controls are arbitrary on each arm.
-/
namespace SmallMachineMerge
open SmallMachinePairCarry SmallMachineSpacing SmallMachineFiveArithmetic

/-- All coordinates in the next four lemmas are shifted by subtracting 2. -/
private def O (Q x y : Int) :=
  4*y=3*x-Q ∨ 4*y=3*x ∨ 4*y=3*x+3*Q

private def R (Q x : Int) := -2 ≤ x ∧ x<Q

variable {Q a b x y : Int}

private theorem stage1 (hq : 4096≤Q) (m : Q%27=19)
    (pa : R Q a) (pb : R Q b) (p : O Q a x) (q : O Q b y)
    (e : x-3*y=6 ∨ x-3*y=6-Q ∨ x-3*y=6-2*Q) :
    3*(a-3*b)=24 ∨ 3*(a-3*b)=24-3*Q ∨ 3*(a-3*b)=24-6*Q := by
  unfold R O at *
  omega

private theorem stage2 (hq : 4096≤Q) (m : Q%27=19)
    (pa : R Q a) (pb : R Q b) (p : O Q a x) (q : O Q b y)
    (e : 3*(x-3*y)=24 ∨ 3*(x-3*y)=24-3*Q ∨ 3*(x-3*y)=24-6*Q) :
    9*(a-3*b)=96+3*Q ∨ 9*(a-3*b)=96-6*Q ∨ 9*(a-3*b)=96-24*Q := by
  unfold R O at *
  omega

private theorem stage3 (hq : 4096≤Q) (m : Q%27=19)
    (pa : R Q a) (pb : R Q b) (p : O Q a x) (q : O Q b y)
    (e : 9*(x-3*y)=96+3*Q ∨ 9*(x-3*y)=96-6*Q ∨ 9*(x-3*y)=96-24*Q) :
    27*(a-3*b)=384+21*Q ∨ 27*(a-3*b)=384-6*Q := by
  unfold R O at *
  omega

private theorem stage4 (hq : 4096≤Q) (m : Q%27=19)
    (pa : R Q a) (pb : R Q b) (p : O Q a x) (q : O Q b y)
    (t : R Q y)
    (e : 27*(x-3*y)=384+21*Q ∨ 27*(x-3*y)=384-6*Q) : False := by
  unfold R O at *
  omega

section Graph
variable {M u v t : Nat}

/-- One genuine pair, with even first input and middle parity q. -/
def Read (M u q v : Nat) := u<M ∧ u%2=0 ∧
  ∃ a : Nat, a<2 ∧ nextLow M u a%2=q ∧ pair M u a=v

/-- Four 01 pairs, then one 0q pair leading to t. -/
def History (M q t : Nat) := ∃ x₄ x₃ x₂ x₁ x₀,
  Read M x₄ 1 x₃ ∧ Read M x₃ 1 x₂ ∧ Read M x₂ 1 x₁ ∧
  Read M x₁ 1 x₀ ∧ Read M x₀ q t

private theorem half {d : Nat} (even : M%2=0) (lt : u<M)
    (e : u%2=0) (b : d<2) :
    2*nextLow M u d=u ∨ 2*nextLow M u d=u+M := by
  rw [nextLow,rule,if_pos e]
  rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
  · rw [Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mul_one,Nat.mod_eq_of_lt (by omega)]
    omega

private theorem on (even : M%2=0) (edge : Read M u 1 v) :
    O M (u-2 : Int) (v-2 : Int) := by
  obtain ⟨l,e,d,b,h,rfl⟩ := edge
  have hv := half even l e b
  have ht := Nat.mod_lt (rule false u+M/2*d) (show 0<M by omega)
  change nextLow M u d<M at ht
  have hr : rule false (nextLow M u d)=(3*nextLow M u d+1)/2 :=
    SmallMachineReturnFork.odd_rule h
  rw [pair,nextLow,hr,Nat.mul_zero,Nat.add_zero]
  unfold O
  by_cases g : (3*nextLow M u d+1)/2<M
  · rw [Nat.mod_eq_of_lt g]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

private theorem off (even : M%2=0) (edge : Read M u 0 v) :
    (4*(v-2 : Int)=(u-2 : Int)-6 ∨ 4*(v-2 : Int)=(u-2 : Int)-6+M) ∧
    2*v<M := by
  obtain ⟨l,e,d,b,h,rfl⟩ := edge
  have hv := half even l e b
  rw [pair,nextLow,rule,if_pos h,Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bound {q : Nat} (e : Read M u q v) : R M (u-2 : Int) := by
  have h := e.1
  unfold R
  omega

theorem forbid (large : 4096≤M) (even : M%2=0) (res : M%27=19)
    (left : History M 0 t) (right : History M 1 t) : False := by
  obtain ⟨a₄,a₃,a₂,a₁,a₀,f₄,f₃,f₂,f₁,f₀⟩ := left
  obtain ⟨b₄,b₃,b₂,b₁,b₀,g₄,g₃,g₂,g₁,g₀⟩ := right
  have h : (4096:Int) ≤ M := by omega
  have m : (M:Int)%27=19 := by omega
  have p := stage1 h m (bound f₁) (bound g₁) (on even f₁) (on even g₁)
  have e := off even f₀
  have r := on even g₀
  unfold O at r
  have s := stage2 h m (bound f₂) (bound g₂) (on even f₂) (on even g₂)
    (p (by omega))
  have u := stage3 h m (bound f₃) (bound g₃) (on even f₃) (on even g₃) s
  exact stage4 h m (bound f₄) (bound g₄) (on even f₄) (on even g₄) (bound g₃) u

private theorem width (i : Nat) :
    4096≤2^(12+18*i) ∧ 2^(12+18*i)%2=0 ∧ 2^(12+18*i)%27=19 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.pow_add,show (2:Nat)^18=262144 by decide]
    omega

/-- No such pair of incoming histories at widths congruent to 12 modulo 18.
The two arms may have unrelated starts and unrelated control choices. -/
theorem noFour {k : Nat} (hk : k%18=12)
    (left : History (2^k) 0 t) (right : History (2^k) 1 t) : False := by
  have p := width (k/18)
  rw [show 12+18*(k/18)=k by omega] at p
  exact forbid p.1 p.2.1 p.2.2 left right

private theorem ordinary (x : Nat) : rule false x =
    if x%2=0 then x/2 else (3*x+1)/2 := by
  split
  · rename_i e
    rw [rule,if_pos e]
  · exact SmallMachineReturnFork.odd_rule (by omega)

/-- The same pair patterns can meet at a different width. -/
theorem example16 : History (2^16) 0 20 ∧ History (2^16) 1 20 := by
  constructor
  · refine ⟨60930,29314,21986,106,80,?_,?_,?_,?_,?_⟩
    · exact ⟨by decide,by decide,1,by simp [pair,nextLow,ordinary]⟩
    · exact ⟨by decide,by decide,0,by simp [pair,nextLow,ordinary]⟩
    · exact ⟨by decide,by decide,1,by simp [pair,nextLow,ordinary]⟩
    · exact ⟨by decide,by decide,0,by simp [pair,nextLow,ordinary]⟩
    · exact ⟨by decide,by decide,0,by simp [pair,nextLow,ordinary]⟩
  · refine ⟨38914,29186,21890,34,26,?_,?_,?_,?_,?_⟩
    · exact ⟨by decide,by decide,0,by simp [pair,nextLow,ordinary]⟩
    · exact ⟨by decide,by decide,0,by simp [pair,nextLow,ordinary]⟩
    · exact ⟨by decide,by decide,1,by simp [pair,nextLow,ordinary]⟩
    · exact ⟨by decide,by decide,0,by simp [pair,nextLow,ordinary]⟩
    · exact ⟨by decide,by decide,0,by simp [pair,nextLow,ordinary]⟩

/-- Start at an even middle m, then read the ordinary start m/2 of
the next pair. Its first control determines the new middle n. -/
def Rotated (Q m q n : Nat) := m<Q ∧ m%2=0 ∧ rule false m%2=q ∧
  ∃ a : Nat, a<2 ∧ nextLow Q (rule false m) a=n

/-- Dropping the high bit of an even middle moves that bit to the
control of an ordinary pair at half the modulus. -/
theorem project {m q n : Nat} (even : M%2=0) (r : Rotated (2*M) m q n) :
    Read M (m%M) q (n%M) := by
  obtain ⟨lt,e,b,a,ha,rfl⟩ := r
  have pos : 0<M := by omega
  have p : m%M%2=0 := by
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero even),e]
  obtain ⟨d,small,h⟩ : ∃ d : Nat, d<2 ∧ nextLow M (m%M) d=rule false m := by
    by_cases l : m<M
    · refine ⟨0,by decide,?_⟩
      rw [nextLow,Nat.mod_eq_of_lt l,rule,if_pos e,Nat.mul_zero,Nat.add_zero,
        Nat.mod_eq_of_lt (by omega)]
    · refine ⟨1,by decide,?_⟩
      rw [nextLow,rule,if_pos p,rule,if_pos e,Nat.mul_one,
          Nat.mod_eq_sub_mod (by omega : M≤m),Nat.mod_eq_of_lt (by omega : m-M<M),
          Nat.mod_eq_of_lt (by omega)]
      omega
  refine ⟨Nat.mod_lt _ pos,p,d,small,by rwa [h],?_⟩
  rw [pair,h,nextLow,nextLow,Nat.mul_zero,Nat.add_zero,Nat.mul_div_cancel_left _ (by decide),
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left M 2),Nat.add_mul_mod_self_left]

private theorem sameHalf {n s : Nat} (lt : n<2*M) (same : s%M=n%M) :
    ∃ a : Nat, a<2 ∧ (s+M*a)%(2*M)=n := by
  let t := s%(2*M)
  have pos : 0<2*M := by omega
  have l : t<2*M := Nat.mod_lt _ pos
  have eq : t%M=n%M := (Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left M 2)).trans same
  by_cases h : t=n
  · exact ⟨0,by decide,by simpa using h⟩
  refine ⟨1,by decide,?_⟩
  rw [Nat.mul_one,← Nat.mod_add_mod]
  change (t+M)%(2*M)=n
  have red (x : Nat) (hx : x<2*M) : (x<M ∧ x%M=x) ∨ (M≤x ∧ x%M=x-M) := by
    by_cases b : x<M
    · exact .inl ⟨b,Nat.mod_eq_of_lt b⟩
    · refine .inr ⟨by omega,?_⟩
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  have a := red t l
  have b := red n lt
  by_cases j : t<M
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

/-- Conversely a pair at M can end at either lift of its endpoint at 2M.
The new middle is prescribed, so a whole finite history can be lifted
from back to front. -/
theorem lift {n q : Nat} (even : M%2=0) (lt : n<2*M)
    (r : Read M u q (n%M)) : ∃ m, m%M=u ∧ Rotated (2*M) m q n := by
  obtain ⟨l,e,d,b,h,g⟩ := r
  let m := u+M*d
  have small : m<2*M := by
    unfold m
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;> simp <;> omega
  have p : m%2=0 := by
    unfold m
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;> simp <;> omega
  have f : nextLow M u d=rule false m := by
    rw [nextLow,rule,if_pos e,rule,if_pos p]
    unfold m
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
    · rw [Nat.mul_zero,Nat.mul_zero,Nat.add_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mul_one,Nat.mul_one,Nat.mod_eq_of_lt (by omega)]
      omega
  rw [f] at h
  rw [pair,f,nextLow,Nat.mul_zero,Nat.add_zero] at g
  obtain ⟨a,ba,ha⟩ := sameHalf lt g
  refine ⟨m,Nat.add_mul_mod_self_left _ _ _ |>.trans (Nat.mod_eq_of_lt l),
          small,p,h,a,ba,?_⟩
  rwa [nextLow,Nat.mul_div_cancel_left _ (by decide)]

def RotHistory (Q q n : Nat) := ∃ m₄ m₃ m₂ m₁ m₀,
  Rotated Q m₄ 1 m₃ ∧ Rotated Q m₃ 1 m₂ ∧ Rotated Q m₂ 1 m₁ ∧
  Rotated Q m₁ 1 m₀ ∧ Rotated Q m₀ q n

theorem projectHistory {q : Nat} (even : M%2=0) (r : RotHistory (2*M) q t) :
    History M q (t%M) := by
  obtain ⟨_,_,_,_,_,a,b,c,d,e⟩ := r
  exact ⟨_,_,_,_,_,project even a,project even b,project even c,project even d,project even e⟩

theorem liftHistory {q : Nat} (even : M%2=0) (lt : t<2*M)
    (r : History M q (t%M)) : RotHistory (2*M) q t := by
  obtain ⟨_,_,_,_,_,a,b,c,d,e⟩ := r
  obtain ⟨m₀,r₀,h₀⟩ := lift even lt e
  rw [← r₀] at d
  obtain ⟨m₁,r₁,h₁⟩ := lift even h₀.1 d
  rw [← r₁] at c
  obtain ⟨m₂,r₂,h₂⟩ := lift even h₁.1 c
  rw [← r₂] at b
  obtain ⟨m₃,r₃,h₃⟩ := lift even h₂.1 b
  rw [← r₃] at a
  obtain ⟨m₄,_,h₄⟩ := lift even h₃.1 a
  exact ⟨m₄,m₃,m₂,m₁,m₀,h₄,h₃,h₂,h₁,h₀⟩

theorem noFourOdd {k : Nat} (hk : k%18=13)
    (left : RotHistory (2^k) 0 t) (right : RotHistory (2^k) 1 t) : False := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  rw [Nat.pow_succ'] at left right
  have h : i%18=12 := by omega
  have even : 2^i%2=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 1≤i by omega))
  exact noFour h (projectHistory even left) (projectHistory even right)

end Graph
end SmallMachineMerge
