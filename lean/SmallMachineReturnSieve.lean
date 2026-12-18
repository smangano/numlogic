import SmallMachineReturnFork
import SmallMachineReturnDigits

/-!
# A simultaneous congruence test for the two returns

H is the ordinary endpoint of the canonical middle residue z after k−1
ticks. Its residue modulo 3 comes from the last odd tick. For odd widths
the two return choices also prescribe its residue modulo 16.
-/
namespace SmallMachineReturnSieve
open SmallMachineSingle SmallMachineThin SmallMachineProgram SmallMachineReserve
open SmallMachineReturnFork SmallMachineDelayed

variable {k x h m v w u : Nat} {S : Nat → Prop}

private theorem index (x i n : Nat) (hi : 0<i) (hn : i<n) :
    bit x 1 + bit x (2*i+1) ≤ count x 1 n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [count]
    by_cases e : i=n
    · subst i
      have one (j : Nat) (b : 0<j) : bit x 1≤count x 1 j := by
        induction j with
        | zero => omega
        | succ j hj =>
          rw [count]
          by_cases f : j=0
          · simp [f,count]
          have := hj (by omega)
          omega
      have := one n hi
      omega
    have := ih (by omega)
    omega

theorem odd_size (hk : 5≤k) (o : k%2=1) (c : candidate k x) :
    H k x%3=2 ∧
    (3*low k x+1<4*2^(k-3) → H k x<3*D k x+2) ∧
    (32*2^(k-3)≤9*low k x+5 → 8*D k x≤H k x ∧ H k x<9*D k x+2) := by
  let n := (k-3)/2
  have b := (profile hk c).2.2
  have p (i : Nat) (hi : i<n) : bit (base k x) (2*i)=0 := by
    unfold n at hi
    have t := index x (i+1) (k/2) (by omega) (by omega)
    have s := c.2.1
    rw [size,o,Nat.one_mul] at s
    rw [c.2.2.1] at t
    have u := read_low hk x (2*i+2) (by omega)
    rw [bit,bit,show 2*i+2+1=2*(i+1)+1 by omega] at u
    unfold base T
    omega
  have e : k-3=2*n := by unfold n; omega
  have d : 2^(k-3)=4^n := by rw [e,Nat.pow_mul]
  have q : 2^(k-1)=4*4^n := by
    rw [show k-1=2+(k-3) by omega,Nat.pow_add,d]
  have l : low k x<4*4^n := by
    rw [← q,low]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  have a : (base k x)%3=2 := by omega
  obtain ⟨r,lo,hi⟩ := SmallMachineReturnDigits.sparse p a
  have lowcase (g : 3*low k x+1<4*4^n) : base k x ≤ 3*4^n := by omega
  have highcase (g : 32*4^n≤9*low k x+5) : 8*4^n ≤ base k x := by omega
  have all : base k x ≤ 9*4^n := by omega
  rw [d]
  unfold H D mass
  rw [e]
  let M := 3^ones (base k x) (2*n)
  have pos : 0<4^n := Nat.pow_pos (by decide)
  have scale (j : Nat) : M*(j*4^n)=4^n*(j*M) := by
    rw [Nat.mul_comm M, Nat.mul_assoc, Nat.mul_left_comm j]
  refine ⟨r,?_,?_⟩
  · intro h
    have t := Nat.mul_le_mul_left M (lowcase h)
    rw [scale] at t
    apply Nat.lt_of_mul_lt_mul_left (a:=4^n)
    rw [Nat.mul_add]
    unfold M at *
    omega
  · intro h
    have a1 := Nat.mul_le_mul_left M (highcase h)
    have a2 := Nat.mul_le_mul_left M all
    rw [scale] at a1 a2
    refine ⟨Nat.le_of_mul_le_mul_left (Nat.le_trans a1 lo) pos,?_⟩
    apply Nat.lt_of_mul_lt_mul_left (a:=4^n)
    rw [Nat.mul_add]
    unfold M at *
    omega

private theorem two_bits (z : Nat) (e : bit z 0=0) (f : bit z 2=0) :
    z%8=0 ∨ z%8=2 := by
  change z%2=0 at e
  change T (T z)%2=0 at f
  have a : T z=z/2 := by rw [T,SmallMachineFiveArithmetic.rule,if_pos e]
  rw [a] at f
  rcases Nat.mod_two_eq_zero_or_one (z/2) with p|p
  · rw [T,SmallMachineFiveArithmetic.rule,if_pos p] at f; omega
  · rw [odd_rule p] at f; omega

private theorem three_bits (z : Nat) (e : z%8=4 ∨ z%8=6) (f : bit z 3=1) :
    z%16=12 ∨ z%16=14 := by
  change T (T (T z))%2=1 at f
  have a : T z=z/2 := by rw [T,SmallMachineFiveArithmetic.rule,if_pos (by omega)]
  rw [a] at f
  rcases Nat.mod_two_eq_zero_or_one (z/2) with p|p
  · have h : T (z/2)=z/2/2 := by rw [T,SmallMachineFiveArithmetic.rule,if_pos p]
    rw [h,odd_rule (by omega)] at f; omega
  · rw [odd_rule p,odd_rule (by omega)] at f; omega

private theorem pow (m : Nat) :
    (m%4=0 ∧ 3^m%16=1) ∨ (m%4=1 ∧ 3^m%16=3) ∨
    (m%4=2 ∧ 3^m%16=9) ∨ (m%4=3 ∧ 3^m%16=11) := by
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

def lowResidue (m : Nat) := if m%4=0 ∨ m%4=3 then 23 else 47
def highResidue (m : Nat) := if m%2=0 then 2 else 8

private theorem residues (a : v%8=0 ∨ v%8=2) (b : u+4*3^m=v)
    (t : bit u 3=1) (p : bit w 1=1) (r : h%3=2) :
    (v=h+9*3^m → w=h → h%48=lowResidue m) ∧
    (v=h → w+3*3^m=h → h%48=highResidue m) := by
  have g := pow m
  have e := three_bits u (by omega) t
  change T w%2=1 at p
  have n : w%2=1 ∨ ¬(v=h+9*3^m ∧ w=h ∨ v=h ∧ w+3*3^m=h) := by omega
  constructor <;> intro j l <;> rw [odd_rule (by omega)] at p
  · unfold lowResidue; split <;> omega
  · unfold highResidue; split <;> omega

private theorem low_bound (r : h%48=lowResidue m) (a : h<3*3^m+2) : 3≤m := by
  by_cases g : m<3
  · rcases (show m=0 ∨ m=1 ∨ m=2 by omega) with p|p|p <;>
      subst m <;> simp [lowResidue] at r a <;> omega
  omega

private theorem high_bound (r : h%48=highResidue m)
    (a : 8*3^m≤h ∧ h<9*3^m+2) : 4≤m := by
  by_cases g : m<4
  · rcases (show m=0 ∨ m=1 ∨ m=2 ∨ m=3 by omega) with p|p|p|p <;>
      subst m <;> simp [highResidue] at r a <;> omega
  omega

theorem odd_sieve (hk : 5≤k) (o : k%2=1) (c : candidate k x) (s : survives k x=true)
    (ca : survives k (A k x)=true) (cb : survives k (B k x)=true) :
    (3*low k x+1<4*2^(k-3) ∧ H k x%48=lowResidue (mass k x) ∧ 3≤mass k x) ∨
    (32*2^(k-3)≤9*low k x+5 ∧ H k x%48=highResidue (mass k x) ∧ 4≤mass k x) := by
  obtain ⟨a,b⟩ := common_bits hk c s
  obtain ⟨p,q⟩ := odd_arms hk o s ca cb
  obtain ⟨r,l,h⟩ := odd_size hk o c
  have g := residues (m:=mass k x) (two_bits _ a b) (correction hk c s) p q r
  rcases endpoints hk c s with ⟨i,j,n⟩|⟨i,j,n⟩
  · have u := g.1 j n
    exact .inl ⟨i,u,low_bound u (l i)⟩
  · have u := g.2 j n
    exact .inr ⟨i,u,high_bound u (h i)⟩

theorem even_sieve (hk : 5≤k) (o : k%2=0) (c : candidate k x) (s : survives k x=true)
    (ca : survives k (A k x)=true) (cb : survives k (B k x)=true) :
    bit x (k-1)=1 ∧ H k x%3=2 ∧
    ((3*low k x+1<4*2^(k-3) ∧ H k x%24=(if mass k x%2=0 then 17 else 23)) ∨
     (32*2^(k-3)≤9*low k x+5 ∧ H k x%24=2)) := by
  obtain ⟨p,q⟩ := even_arms hk o ca cb
  obtain ⟨a,b⟩ := common_bits hk c s
  have t := two_bits _ a b
  change T (V k x)%2=1 at p
  rw [T,SmallMachineFiveArithmetic.rule,if_pos (by omega)] at p
  have v : V k x%8=2 := by omega
  have r : H k x%3=2 := by
    have u := read_low hk x (k-2) (by omega)
    rw [show k-2+1=k-1 by omega,q,show k-2=k-4+1+1 by omega,bit,bit] at u
    change bit (base k x) (k-4)=1 at u
    rw [H,show k-3=k-4+1 by omega,(last _ _).1]
    rw [(last _ _).2.2] at u
    exact (congrArg (fun z => z%3) (odd_rule u)).trans (by omega)
  refine ⟨q,r,?_⟩
  have g := pow (mass k x)
  rcases endpoints hk c s with ⟨i,j,_⟩|⟨i,j,_⟩
  · unfold D at j
    exact .inl ⟨i,by split <;> omega⟩
  · exact .inr ⟨i,by omega⟩

theorem actual (hk : 5≤k) (c : candidate k x) :
    ones x k=x%2+2+mass k x := by
  have u : ones (T x) (k-1)=ones (low k x) (k-1) := by
    have eq (n : Nat) (l : n<k) : ones (T x) n=ones (low k x) n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have p := read_low hk x n (by omega)
        rw [bit] at p
        rw [(last _ _).2.1,(last (low k x) n).2.1,ih (by omega),
            ← (last _ _).2.2,← (last _ _).2.2]
        exact congrArg _ p.symm
    exact eq _ (by omega)
  have t : ones x k=x%2+ones (T x) (k-1) := by
    conv => lhs; rw [show k=k-1+1 by omega,ones]
  obtain ⟨a,b,_⟩ := profile hk c
  unfold T at b
  rw [t,u,show k-1=k-3+1+1 by omega,ones,ones,a,b]
  unfold mass base T
  omega

theorem odd_escape (hk : 5≤k) (o : k%2=1) (c : candidate k x)
    (few : ones x k<x%2+5 ∨
          (32*2^(k-3)≤9*low k x+5 ∧ ones x k<x%2+6)) :
    tree k 2 x=false := by
  cases s : tree k 2 x with
  | false => rfl
  | true =>
    simp only [tree,Bool.and_eq_true] at s
    have t := odd_sieve hk o c s.1.1 s.1.2.1.1 s.2.1.1
    have d := actual hk c
    have l : 0<2^(k-3) := Nat.pow_pos (by decide)
    omega

end SmallMachineReturnSieve
