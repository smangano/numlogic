import SmallMachineSingleTime
import SmallMachineDelayed

/-!
# Two survival tests on a single ordinary trajectory

At the first pair, the two possible middle residues are z and z+Q/2.
This module projects both returns onto t=T²(z). The coordinates H and D
are the ordinary endpoint and multiplier of t in k-3 ticks.
-/
namespace SmallMachineReturnFork
open SmallMachineSingle SmallMachineThin SmallMachineProgram SmallMachineSpacing
open SmallMachinePairCarry SmallMachineReserve SmallMachineFiveArithmetic
open SmallMachineDelayed

variable {k x j d z y b : Nat} {S : Nat → Prop}

abbrev T := rule false
def low (k x : Nat) := T x % 2^(k-1)
def base (k x : Nat) := T (T (low k x))
def H (k x : Nat) := finish (base k x) (k-3)
def mass (k x : Nat) := ones (base k x) (k-3)
def D (k x : Nat) := 3^mass k x

theorem odd_rule (h : x%2=1) : T x=(3*x+1)/2 := by
  have t := shortcut (x/2)
  rw [show 2*(x/2)+1=x by omega] at t
  unfold T
  omega

theorem read_low (hk : 5≤k) (x i : Nat) (hi : i+1<k) :
    bit (low k x) i=bit x (i+1) := by
  rw [bit]

  have dvd := Nat.pow_dvd_pow 2 (show i+1≤k-1 by omega)
  have h := actual_bit (x:=low k x) (y:=T x) (k:=k) (t:=i) 0
    (by omega) (Nat.mod_mod_of_dvd _ dvd)
  exact (actual_bit (x:=low k x) 0 (by omega) rfl).symm.trans h

theorem profile (hk : 5≤k) (c : candidate k x) :
    low k x%2=1 ∧ T (low k x)%2=1 ∧ 4*base k x=9*low k x+5 := by
  have u : low k x%2=1 := (read_low hk x 0 (by omega)).trans c.2.2.1
  have v : T (low k x)%2=1 := (read_low hk x 1 (by omega)).trans c.2.2.2
  refine ⟨u,v,?_⟩
  rw [base,odd_rule v,odd_rule u]
  rw [odd_rule u] at v
  omega

private theorem middles {u} (l : 0<d) (a : b<2) :
    let M := fun i => (u+4*d*i)%(8*d)
    let z := u%(4*d)
    (M b=z ∧ M (1-b)=z+4*d) ∨ (M b=z+4*d ∧ M (1-b)=z) := by
  have r : (u%(8*d))%(4*d)=u%(4*d) :=
    Nat.mod_mod_of_dvd _ (show 4*d ∣ 8*d from ⟨2,by omega⟩)
  have s := Nat.mod_lt u (show 0<8*d by omega)
  have w : (u+4*d)%(8*d)=(u%(8*d)+4*d)%(8*d) := (Nat.mod_add_mod _ _ _).symm
  dsimp only
  rcases (show b=0 ∨ b=1 by omega) with h|h <;>
    simp only [h,Nat.sub_zero,Nat.sub_self,Nat.mul_one,Nat.mul_zero,Nat.add_zero,w]
  all_goals
    by_cases f : u%(8*d)<4*d
    · rw [Nat.mod_eq_of_lt f] at r
      rw [Nat.mod_eq_of_lt (show u%(8*d)+4*d<8*d by omega)]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : 4*d≤u%(8*d)),Nat.mod_eq_of_lt (by omega)] at r
      rw [Nat.mod_eq_sub_mod (by omega : 8*d≤u%(8*d)+4*d),
          Nat.mod_eq_of_lt (by omega : u%(8*d)+4*d-8*d<8*d)]
      omega

def Side (z d y b : Nat) : Prop :=
  (3*z+1<4*d ∧ y=T z+6*d ∧ b=T z) ∨
  (8*(4*d)≤9*z+5 ∧ y=T z ∧ b+2*d=T z)

private theorem geometry (lt : z<4*d) (hz : z%2=1)
    (h : (y=T z%(8*d) ∧ b=T (z+4*d)%(8*d)) ∨
         (b=T z%(8*d) ∧ y=T (z+4*d)%(8*d))) (guard : 16*d≤3*y+1) :
    Side z d y b := by
  have z1 := odd_rule hz
  have z2 := odd_rule (x:=z+4*d) (by omega)
  rw [Nat.mod_eq_of_lt (show T z<8*d by omega)] at h
  unfold Side
  by_cases a : T (z+4*d)<8*d
  · rw [Nat.mod_eq_of_lt a] at h
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt a),
        Nat.mod_eq_of_lt (show T (z+4*d)-8*d<8*d by omega)] at h
    omega

theorem side (hk : 5≤k) (c : candidate k x) (s : survives k x=true) :
    Side (low k x) (2^(k-3)) (play k x) (change k x) := by
  have e : 2^(k-1)=4*2^(k-3) := by
    rw [show k-1=2+(k-3) by omega,Nat.pow_add]
  have q : 2^k=8*2^(k-3) := by
    conv => lhs; rw [show k=3+(k-3) by omega,Nat.pow_add]
  have l : 0<2^(k-3) := Nat.pow_pos (by decide)
  apply geometry _ (profile hk c).1
  · have p := middles (u:=T x) l (lawful k x).1
    simp only [play,change,pair,nextLow,low,e,q,Nat.mul_zero,Nat.add_zero,
      show 8*2^(k-3)/2=4*2^(k-3) by omega]
    simp only [T] at p ⊢
    rcases p with ⟨p,r⟩|⟨p,r⟩ <;> rw [p,r] <;> simp
  · simp only [survives,Bool.and_eq_true,delta,decide_eq_true_eq] at s
    omega
  · rw [low,e]
    exact Nat.mod_lt _ (by omega)

def V (k x : Nat) := finish (T (play k x)) (k-3)
def W (k x : Nat) := finish (T (change k x)) (k-3)
def M (k x : Nat) := nextLow (2^k) (play k x) 1
def U (k x : Nat) := finish (M k x) (k-3)

private theorem even_d (hk : 5≤k) : 2^(k-3)%2=0 :=
  Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 1≤k-3 by omega))

theorem endpoints (hk : 5≤k) (c : candidate k x) (s : survives k x=true) :
    (3*low k x+1<4*2^(k-3) ∧ V k x=H k x+9*D k x ∧ W k x=H k x) ∨
    (32*2^(k-3)≤9*low k x+5 ∧ V k x=H k x ∧ W k x+3*D k x=H k x) := by
  have e := (profile hk c).2.1
  have h := even_d hk
  rcases side hk c s with ⟨l,a,b⟩|⟨l,a,b⟩
  · have g : T (play k x)=base k x+2^(k-3)*9 := by
      rw [base,odd_rule (x:=play k x) (by omega),odd_rule e]
      omega
    left
    refine ⟨l,?_,?_⟩
    · rw [V,g,(SmallMachineDelayed.transport _ _ _).2,H,D,mass,Nat.mul_comm 9]
    · rw [W,b]; rfl
  · have g : base k x=T (change k x)+2^(k-3)*3 := by
      rw [base,odd_rule e,odd_rule (x:=change k x) (by omega)]
      omega
    right
    refine ⟨by omega,?_,?_⟩
    · rw [V,a]; rfl
    · unfold W H D mass
      obtain ⟨p,q⟩ := SmallMachineDelayed.transport (T (change k x)) 3 (k-3)
      rw [g,p,q,Nat.mul_comm 3]

theorem correction (hk : 5≤k) (c : candidate k x) (s : survives k x=true) :
    U k x+4*D k x=V k x := by
  have q : 2^k=8*2^(k-3) := by
    conv => lhs; rw [show k=3+(k-3) by omega,Nat.pow_add]
  have e := (profile hk c).2.1
  have l : play k x<2^k := pair_lt c.1
  have h := even_d hk
  have r := side hk c s
  simp only [survives,Bool.and_eq_true,delta,decide_eq_true_eq] at s
  have g : M k x+2^(k-3)*4=T (play k x) := by
    change (T (play k x)+2^k/2*1)%2^k+2^(k-3)*4=T (play k x)
    rw [odd_rule s.1.1,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  have a : ones (T (play k x)) (k-3)=mass k x := by
    unfold mass
    rcases r with ⟨_,j,_⟩|⟨_,j,_⟩
    · have y : T (play k x)=base k x+2^(k-3)*9 := by
        rw [base,odd_rule (x:=play k x) (by omega),odd_rule e]
        omega
      rw [y,(SmallMachineDelayed.transport _ _ _).1]
    · rw [j]; rfl
  rw [U,V,D,← a,← g]
  obtain ⟨p,u⟩ := SmallMachineDelayed.transport (M k x) 4 (k-3)
  rw [p,u,Nat.mul_comm 4]

private theorem advance (x i j : Nat) : bit x (i+j)=bit (finish x i) j := by
  induction i generalizing x with
  | zero => simp [finish]
  | succ i ih => rw [Nat.succ_add,bit,finish,ih]

theorem common_bits (hk : 5≤k) (c : candidate k x) (s : survives k x=true) :
    bit (V k x) 0=0 ∧ bit (V k x) 2=0 := by
  have a : bit x (k%2)=0 ∨ k%2=1 := by
    rcases Nat.mod_two_eq_zero_or_one k with e|o
    · left
      have h := c.2.1
      rw [size,e,Nat.zero_mul,Nat.add_zero] at h
      have u : ∀ n, 2≤n → bit x 0 + bit x 2 ≤ count x 0 n := by
        intro n; induction n with
        | zero => omega
        | succ n ih =>
          intro m
          rw [count]
          by_cases j : n=1
          · simp [j,count]
          have := ih (by omega)
          omega
      have v := u (k/2) (by omega)
      rw [e]; have := c.2.2.2; omega
    · exact .inr o
  have f : delta (2^k) x=false := by
    have h := c.2.1
    have g := forced_le k x
    have t : 1≤count x 1 (k/2) := by
      have u (n : Nat) (hn : 1≤n) : 1≤count x 1 n := by
        induction n with
        | zero => omega
        | succ n ih =>
          rw [count]
          by_cases j : n=0
          · simp [j,count,c.2.2.1]
          have := ih (by omega)
          omega
      exact u _ (by omega)
    cases u : delta (2^k) x
    · rfl
    have b : forced k x=1 := by simp [forced,u]
    rcases Nat.mod_two_eq_zero_or_one k with e|o
    · rw [e,bit] at a; omega
    · rw [size,o,Nat.one_mul,b] at h; omega
  have z : bit (play k x) (k-2)=0 := by
    rw [play,inserted hk,delay_formula _ _ _ (lawful _ _).1,free_wire f,if_pos rfl]
  have y : bit (play k x) k=0 := by
    simp only [survives,Bool.and_eq_true,decide_eq_true_eq] at s
    exact s.2
  have aux (i : Nat) : bit (V k x) i=bit (play k x) (k-3+i+1) := by
    rw [V,← advance,bit]
  rw [aux,aux,show k-3+0+1=k-2 by omega,show k-3+2+1=k by omega]
  exact ⟨z,y⟩

theorem signal (hk : 5≤k) (s : survives k x=true) : bit x 1=1 ∧ bit x 2=1 := by
  simp only [survives,Bool.and_eq_true] at s
  have g : forced k (play k x)=1 := by simp [forced,s.1]
  have m := paid (k:=k) (by omega) x (wire k x)
  have f := forced_le k (play k x)
  rw [← bit.eq_1] at f
  unfold play at f g
  rw [shift_bit (by omega) _ _ _ (by omega),if_neg (by omega),Nat.add_zero] at f
  have := SmallMachineMinimize.bit_le x 1
  have h := SmallMachineMinimize.bit_le x 2
  omega

theorem even_arms (hk : 5≤k) (e : k%2=0) (ca : survives k (A k x)=true)
    (cb : survives k (B k x)=true) :
    bit (V k x) 1=1 ∧ bit x (k-1)=1 := by
  have p := (signal hk ca).1
  have q := (signal hk cb).1
  rw [A,L,show (k+1)/2=(k+1)/2-1+1 by omega,run,
      SmallMachineSingle.transport hk _ _ _ (by omega),
      show 2*((k+1)/2-1)+1=k-1 by omega] at p
  rw [B,L,SmallMachineSingle.transport hk _ _ _ (by omega),change,
      shift_bit (by omega) _ _ _ (by omega),if_neg (by omega),
      show 2+(2*((k+1)/2-2)+1)=k-1 by omega] at q
  refine ⟨?_,q⟩
  rw [V,← advance]
  rw [show k-1=k-3+1+1 by omega,bit] at p
  exact p

theorem odd_arms (hk : 5≤k) (e : k%2=1) (s : survives k x=true)
    (ca : survives k (A k x)=true) (cb : survives k (B k x)=true) :
    bit (U k x) 3=1 ∧ bit (W k x) 1=1 := by
  have p := (signal hk ca).2
  have q := (signal hk cb).2
  rw [A,L,show (k+1)/2=(k+1)/2-2+1+1 by omega,run,run,
      SmallMachineSingle.transport hk _ _ _ (by omega),
      show 2*((k+1)/2-2)+2=k-1 by omega] at p
  rw [B,L,SmallMachineSingle.transport hk _ _ _ (by omega),
      show 2*((k+1)/2-2)+2=k-3+1+1 by omega,bit] at q
  simp only [survives,Bool.and_eq_true] at s
  have t : play k (play k x)=T (M k x)%2^k := by
    rw [play,wire,s.1,if_pos rfl,pair,nextLow,Nat.mul_zero,Nat.add_zero]; rfl
  have w : bit (T (M k x)%2^k) (k-1)=bit (T (M k x)) (k-1) :=
    (actual_bit (x:=T (M k x)%2^k) (t:=k-1) (k:=k) 0 (by omega) rfl).symm.trans
      (actual_bit 0 (by omega) (by rw [show k-1+1=k by omega,Nat.mod_mod]))
  rw [t,w] at p
  rw [W,U,← advance,← advance,show k-3+3=k-1+1 by omega,bit]
  exact ⟨p,q⟩

end SmallMachineReturnFork
