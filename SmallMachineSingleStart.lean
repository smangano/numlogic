import SmallMachineSingleTime

/-!
# Single-one starts requiring more than half a width

The two arithmetic families have the same parity prefix 011, then
zeros through tick k−1. The first affected parity at tick k differs.
In either case the greedy successor is forced and its own parity
at tick k is zero.
-/
namespace SmallMachineSingleStart
open SmallMachineSingle SmallMachineThin SmallMachineProgram SmallMachineSpacing
open SmallMachinePairCarry SmallMachineReserve SmallMachineFiveArithmetic

private theorem odd_tick {x : Nat} (h : x%2=1) : rule false x=(3*x+1)/2 := by
  have t := shortcut (x/2)
  rw [show 2*(x/2)+1=x by omega] at t
  omega

private theorem skip (n d i : Nat) :
    bit (2^n*d) (n+i)=bit d i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.succ_add,bit,even,ih]

private theorem before {n i : Nat} (d : Nat) (h : i<n) :
    bit (2^n*d) i=0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    cases i with
    | zero => rw [bit]; omega
    | succ i => rw [bit,even,ih (by omega)]

theorem profile {x n d : Nat} (eq : 9*x+10=8*(2^n*d)) :
    x%8=6 ∧ bit x 1=1 ∧ bit x 2=1 ∧
    (∀ i, 3≤i → i<n+3 → bit x i=0) ∧ bit x (n+3)=d%2 := by
  have e : rule false x=x/2 := by rw [rule,if_pos (by omega)]
  have o := odd_tick (x:=x/2) (by omega)
  have t := odd_tick (x:=(3*(x/2)+1)/2) (by omega)
  have z : (3*((3*(x/2)+1)/2)+1)/2=2^n*d := by omega
  have rest (i : Nat) : bit x (i+3)=bit (2^n*d) i := by
    rw [bit,e,bit,o,bit,t,z]
  refine ⟨by omega,?_,?_,?_,?_⟩
  · rw [bit,e,bit]; omega
  · rw [bit,e,bit,o,bit]; omega
  · intro i lo hi
    rw [show i=i-3+3 by omega,rest,before d (by omega)]
  · rw [rest]
    exact skip n d 0

theorem total {k x : Nat} (hk : 5≤k) (e : x%8=6)
    (u : bit x 1=1) (v : bit x 2=1)
    (z : ∀ i, 3≤i → i<k → bit x i=0) : size k x=1 := by
  have t (n : Nat) (lo : 2≤n) (hi : n≤k/2) : count x (k%2) n=1 := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases a : n=1
      · subst n
        rcases Nat.mod_two_eq_zero_or_one k with h|h
        · simp [h,count,v,show bit x 0=0 by rw [bit]; omega]
        · simp [h,count,u,z 3 (by omega) (by omega)]
      rw [count,ih (by omega) (by omega),z _ (by omega) (by omega)]
  have f : forced k x=0 := by
    have := forced_le k x
    omega
  rw [size,t (k/2) (by omega) (by omega),f]; simp

private theorem triggered {n y : Nat} (e : y%2=1) (bound : 2*2^(n+3)≤3*y+1)
    (eq : 3*y+1=20*2^n ∨ 3*y+1=16*2^n) :
    delta (2^(n+3)) y=true ∧ bit y (n+3)=0 := by
  refine ⟨by simp [delta,e,bound],?_⟩
  rcases eq with h|h
  · rw [bit,odd_tick e,show (3*y+1)/2=2^(n+1)*5 by rw [Nat.pow_succ']; omega,
        show n+2=n+1+1 by omega,skip]
    decide +kernel
  · rw [bit,odd_tick e,show (3*y+1)/2=2^(n+2)*2 by rw [Nat.pow_add]; omega]
    exact skip (n+2) 2 0

private theorem successor {n x a : Nat} (e : x%8=6)
    (t : (a=1 ∧ 9*x+10=8*2^n) ∨ (a=0 ∧ 9*x+10=64*2^n)) :
    let y := pair (2^(n+3)) x a
    y%2=1 ∧ 2*2^(n+3)≤3*y+1 ∧ (3*y+1=20*2^n ∨ 3*y+1=16*2^n) := by
  have q : 2^(n+3)=8*2^n := by rw [Nat.pow_add]; omega
  have m : nextLow (2^(n+3)) x a=x/2+4*2^n*a := by
    rw [nextLow,rule,if_pos (by omega),q,show 8*2^n/2=4*2^n by omega,
        Nat.mod_eq_of_lt]
    rcases t with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp <;> omega
  have o := odd_tick (x:=x/2+4*2^n*a) (by rw [Nat.mul_assoc 4]; omega)
  dsimp only [pair]
  rw [m,nextLow,o,Nat.mul_zero,Nat.add_zero,q,Nat.mod_eq_of_lt (show (3*(x/2+4*2^n*a)+1)/2<8*2^n by
    rcases t with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega)]
  all_goals rcases t with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

theorem start {k x : Nat} (hk : 6≤k)
    (family : (k%2=0 ∧ 9*x+10=2^k) ∨ (k%2=1 ∧ 9*x+10=8*2^k)) :
    x<2^k ∧ size k x=1 ∧ survives k x=true := by
  obtain ⟨n,rfl⟩ : ∃ n,k=n+3 := ⟨k-3,by omega⟩
  have q : 2^(n+3)=8*2^n := by rw [Nat.pow_add]; omega
  obtain ⟨d,eq,dc⟩ : ∃ d, 9*x+10=8*(2^n*d) ∧
      ((d%2=1 ∧ 9*x+10=8*2^n) ∨ (d%2=0 ∧ 9*x+10=64*2^n)) := by
    rcases family with h|h
    · exact ⟨1,by omega,.inl ⟨rfl,by omega⟩⟩
    · exact ⟨8,by omega,.inr ⟨rfl,by omega⟩⟩
  obtain ⟨e,u,v,z,b⟩ := profile eq
  have g : delta (2^(n+3)) x=false := by
    simp only [delta,decide_eq_false_iff_not]
    omega
  refine ⟨by omega,total (by omega) e u v z,?_⟩
  have y := successor e dc
  have endrow := triggered y.1 y.2.1 y.2.2
  simp only [survives,play,free_wire g,b,Bool.and_eq_true,decide_eq_true_eq]
  exact endrow

end SmallMachineSingleStart
