import SmallMachineReturnSieve

/-!
# The sparse boundary case at even widths

With only three odd ticks, both tests could pass only on the high
branch 18x+20=17Q. Its shorter return goes to 70 at every possible
width, and 70 fails the next test.
-/
namespace SmallMachineReturnEven
open SmallMachineSingle SmallMachineReturnSieve SmallMachineThin SmallMachineProgram
open SmallMachineSpacing SmallMachineReserve SmallMachinePairCarry
open SmallMachineFiveArithmetic SmallMachineReturnFork SmallMachineDelayed

variable {k x n t : Nat}

private theorem halve (n t : Nat) (e : ones t n=0) :
    t=2^n*finish t n := by
  induction n generalizing t with
  | zero => simp [finish]
  | succ n ih =>
    rw [ones] at e
    rw [finish,Nat.pow_succ',Nat.mul_assoc,← ih _ (by omega),rule,if_pos (by omega)]
    omega

private theorem head (hk : 5≤k) (ev : k%2=0) (c : candidate k x) : x%2=0 := by
  have t (n : Nat) (g : 2≤n) : x%2+bit x 2≤count x 0 n := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [count]
      by_cases e : n=1
      · simp [e,count,bit.eq_1]
      have := ih (by omega)
      omega
  have d := t (k/2) (by omega)
  have h := c.2.1
  rw [size,ev] at h
  have := c.2.2.2
  omega

theorem boundary (hk : 5≤k) (ev : k%2=0) (c : candidate k x) (few : ones x k≤3)
    (s : survives k x=true) (a : survives k (A k x)=true) (b : survives k (B k x)=true) :
    18*x+20=17*2^k ∧ H k x=26 ∧ bit x k=0 := by
  obtain ⟨p,r,d⟩ := even_sieve hk ev c s a b
  have e := head hk ev c
  have g := actual hk c
  have h := (SmallMachineReturnFork.profile hk c).2.2
  have small : 2*low k x=x := by
    have l := c.1
    have q : 2^k=2*2^(k-1) := by
      conv => lhs; rw [show k=(k-1)+1 by omega,Nat.pow_succ']
    rw [low,T,rule,if_pos e,Nat.mod_eq_of_lt (by omega)]
    omega
  have q := read_low hk x (k-2) (by omega)
  rw [show k-2+1=k-1 by omega,p,show k-2=k-4+1+1 by omega,bit,bit] at q
  change bit (base k x) (k-4)=1 at q
  rw [(last _ _).2.2] at q
  let u := finish (base k x) (k-4)
  have z : mass k x=ones (base k x) (k-4)+1 := by
    rw [mass,show k-3=k-4+1 by omega,(last _ _).2.1,q]
  have l : base k x=2^(k-4)*u := halve _ _ (by omega)
  have v : H k x=(3*u+1)/2 := by
    rw [H,show k-3=k-4+1 by omega,(last _ _).1]
    exact odd_rule q
  have w : 2^k=16*2^(k-4) := by
    conv => lhs; rw [show k=4+(k-4) by omega,Nat.pow_add]
  have w' : 2^(k-3)=2*2^(k-4) := by rw [show k-3=k-4+1 by omega,Nat.pow_succ']
  have pos : 0<2^(k-4) := Nat.pow_pos (by decide)
  have bound : u≤18 := by
    have j := c.1
    have m : 2^(k-4)*u ≤ 2^(k-4)*18 := by omega
    exact Nat.le_of_mul_le_mul_left m pos
  have m : mass k x=1 := by omega
  rw [m,if_neg (by decide : ¬ (1:Nat)%2=0)] at d
  have f : u=17 := by
    change u%2=1 at q
    have ex : u≠15 := by
      intro t
      rw [t] at l v
      omega
    have ex1 : u≠1 := by
      intro t
      rw [t] at l v
      omega
    omega
  rw [f] at l v
  have b0 : bit x k=H k x%2 := by
    have t : rule false x=low k x := by
      rw [rule,if_pos e]; omega
    rw [show bit x k=bit x (k-3+1+1+1) by congr 1; omega,bit,t,bit,bit,
        (last _ _).2.2]
    rfl
  exact ⟨by omega,v,by omega⟩

private theorem skip (n t i : Nat) : bit (2^n*t) (n+i)=bit t i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.succ_add,bit,even,ih]

theorem seventy (ev : k%2=0) (hk : 8≤k) : bit 70 k=0 := by
  obtain ⟨n,g⟩ : ∃ n,k=2*n+8 := ⟨k/2-4,by omega⟩
  rw [g]
  have h (n : Nat) : bit 2 (2*n)=0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ,bit,bit,show rule false (rule false 2)=2 by decide +kernel,ih]
  cases n with
  | zero => decide +kernel
  | succ n =>
    rw [show 2*(n+1)+8=2*n+10 by omega]
    have read (i j : Nat) (y : Nat) : bit y (i+j)=bit (finish y j) i := by
      induction j generalizing y with
      | zero => rfl
      | succ j ih => rw [Nat.add_succ,bit,finish,ih]
    rw [read,show finish 70 10=2 by decide +kernel,h]

private theorem zeros (ev : k%2=0) (r : 2*n+8≤k) :
    run k n (2^(2*n)*70)=70 := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    let x := 2^(2*(n+1))*70
    have p : x=4*(2^(2*n)*70) := by
      unfold x
      rw [show 2*(n+1)=2+2*n by omega,Nat.pow_add,Nat.mul_assoc]
    have l : x<2^k := by
      have b := Nat.pow_le_pow_right (by decide : 0<2) r
      rw [Nat.pow_add] at b
      have := Nat.pow_pos (n:=2*(n+1)) (by decide : 0<2)
      unfold x
      omega
    have a : wire k x=0 := by
      rw [free_wire (by simp only [delta,decide_eq_false_iff_not]; omega)]
      have t := skip (2*(n+1)) 70 (k-2*(n+1))
      rw [show 2*(n+1)+(k-2*(n+1))=k by omega,seventy (by omega) (by omega)] at t
      exact t
    have q : play k x=2^(2*n)*70 := by
      rw [play,a,pair]
      have f : nextLow (2^k) x 0=x/2 := by
        rw [nextLow,rule,if_pos (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      rw [f,nextLow,rule,if_pos (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    change run k (n+1) x=70
    rw [run,q,ih (by omega)]

theorem collapse (hk : 8≤k) (ev : k%2=0) (eq : 18*x+20=17*2^k) (p : bit x k=0) :
    B k x=70 := by
  let R := 2^(k-8)
  have l : 0<R := Nat.pow_pos (by decide)
  have q : 2^k=256*R := by
    conv => lhs; rw [show k=8+(k-8) by omega,Nat.pow_add]
  have b : wire k x=0 := by
    rw [free_wire (by simp only [delta,decide_eq_false_iff_not]; omega),p]
  let y := change k x
  have first : 3*y+1=352*R := by
    have f : nextLow (2^k) x (1-wire k x)=x/2+128*R := by
      rw [b,nextLow,rule,if_pos (by omega),show 1-0=1 by decide,Nat.mul_one,
          Nat.mod_eq_of_lt (by omega)]
      omega
    unfold y change
    rw [pair,f,nextLow,Nat.mul_zero,Nat.add_zero]
    change 3*(T (x/2+128*R)%2^k)+1=_
    rw [odd_rule (by omega),Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  have py : T y=176*R := by rw [odd_rule (by omega)]; omega
  have a : wire k y=1 := by
    rw [free_wire (by simp only [delta,decide_eq_false_iff_not]; omega)]
    have t := skip (k-8) 176 7
    rw [show k-8+7=k-1 by omega] at t
    have u : rule false y=2^(k-8)*176 := py.trans (Nat.mul_comm _ _)
    conv => lhs; rw [show k=k-1+1 by omega,bit,u,t]
    decide +kernel
  have second : play k y=24*R := by
    have f : nextLow (2^k) y 1=48*R := by
      change (T y+2^k/2*1)%2^k=_
      rw [py,Nat.mul_one,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    rw [play,a,pair,f,nextLow,rule,if_pos (by omega),Nat.mul_zero,Nat.add_zero,
        Nat.mod_eq_of_lt (by omega)]
    omega
  have c : wire k (24*R)=1 := by
    rw [free_wire (by simp only [delta,decide_eq_false_iff_not]; omega),Nat.mul_comm 24]
    have h := skip (k-8) 24 8
    rw [show k-8+8=k by omega] at h
    exact h.trans (by decide +kernel)
  have third : play k (24*R)=R*70 := by
    have f : nextLow (2^k) (24*R) 1=140*R := by
      rw [nextLow,rule,if_pos (by omega),Nat.mul_one,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [play,c,pair,f,nextLow,rule,if_pos (by omega),Nat.mul_zero,Nat.add_zero,
        Nat.mod_eq_of_lt (by omega)]
    omega
  let n := k/2-4
  change run k ((k+1)/2-2) y=70
  rw [show (k+1)/2-2=n+1+1 by unfold n; omega,run,second,run,third]
  have t : R=2^(2*n) := by unfold n R; congr 1; omega
  rw [t,zeros ev (by unfold n; omega)]

theorem even_escape (hk : 5≤k) (ev : k%2=0) (c : candidate k x)
    (few : ones x k≤3) : tree k 2 x=false := by
  cases s : tree k 2 x with
  | false => rfl
  | true =>
    simp only [tree,Bool.and_eq_true] at s
    have b := s.2.1.1
    obtain ⟨eq,_,p⟩ := boundary hk ev c few s.1.1 s.1.2.1.1 b
    have l : 8≤k := by
      by_cases f : k=6
      · rw [f] at eq; omega
      omega
    rw [collapse l ev eq p] at b
    have z : 256≤2^k := Nat.pow_le_pow_right (by decide : 0<2) l
    have a : wire k 70=0 := by rw [free_wire (by simp [delta]), seventy ev l]
    have j : play k 70=53 := by
      rw [play,a,pair]
      have t : nextLow (2^k) 70 0=35 := by
        rw [nextLow,show rule false 70=35 by decide +kernel,Nat.mul_zero,Nat.add_zero,
          Nat.mod_eq_of_lt (by omega)]
      rw [t,nextLow,show rule false 35=53 by decide +kernel,Nat.mul_zero,Nat.add_zero,
          Nat.mod_eq_of_lt (by omega)]
    simp only [survives,j,Bool.and_eq_true,delta,decide_eq_true_eq] at b
    omega

end SmallMachineReturnEven
