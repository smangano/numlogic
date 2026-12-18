import SmallMachineReserve
import SmallMachineLaunch133

/-!
# A family where a positive endpoint must spend more than it earned

At widths 133 + 2^22 n, the fixed post-load controls 0011011110
give the same first 24 low parities after the long odd run. The last
five are 00001. Every legal replacement has credit one but must lose
two units before reaching zero is possible.
-/

namespace SmallMachineOverdraft
open SmallMachineRepay SmallMachinePairCarry SmallMachineReturns
open SmallMachineProgram SmallMachineStream SmallMachineSurplus
open SmallMachineSpacing SmallMachineReserve SmallMachineLaunch133

def width (n : Nat) := 133+2^22*n

theorem period (n : Nat) :
    (1420331*3^(width n-24))%2^24=5397489 := by
  have power (i : Nat) : ∃ b : Nat, 3^(2^(i+1))=1+2^(i+3)*b := by
    induction i with
    | zero => exact ⟨1,by decide⟩
    | succ i ih =>
      obtain ⟨b,h⟩ := ih
      refine ⟨b+2^(i+2)*b*b,?_⟩
      rw [Nat.pow_succ 2 (i+1),Nat.pow_mul,h,show i+1+3=i+3+1 by omega,
          Nat.pow_succ 2 (i+3),Nat.pow_succ 2 (i+2)]
      grind
  have lift (i : Nat) : 3^(2^(i+1))%2^(i+3)=1 := by
    obtain ⟨b,h⟩ := power i
    rw [h, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]
  have e := lift 21
  rw [show 21+1=22 by decide,show 21+3=24 by decide] at e
  rw [show width n-24=109+2^22*n by unfold width; omega,Nat.pow_add,Nat.pow_mul 3,
      ← Nat.mul_assoc,← Nat.mul_mod_mod, Nat.pow_mod _ n, e,Nat.one_pow]

variable {k z : Nat}

theorem no_funds (hk : 5≤k)
    (hz : bit z 0=0 ∧ bit z 1=0 ∧ bit z 2=0 ∧ bit z 3=0 ∧ bit z 4=1) :
    ¬Protected (2^k) 0 z 1 := by
  obtain ⟨e0,e1,e2,e3,e4⟩ := hz
  intro back
  cases back with
  | stop => contradiction
  | @step _ a _ _ _ _ _ rest =>
    have zero : weight z (nextLow (2^k) z a) = -1 := by
      unfold weight
      rw [pair_parity (by omega),e1,show z%2=0 from e0]; decide
    have h (i : Nat) (hi : i≤2) :
        bit (pair (2^k) z a) i = bit z (2+i) := by
      rw [shift_bit (by omega) _ _ _ (by omega),if_neg (by omega)]
    let y := pair (2^k) z a
    have f0 : y%2=0 := (h 0 (by decide)).trans e2
    have f1 : bit y 1=0 := (h 1 (by decide)).trans e3
    have f2 : bit y 2=1 := (h 2 (by decide)).trans e4
    rw [zero,show (1 : Int)+ -1=0 by decide] at rest
    have bad (u : Nat) (b0 : u%2=0) (b1 : bit u 1=0) (b2 : bit u 2=1) :
        ¬Protected (2^k) 0 u 0 := by
      intro r
      cases r with
      | stop => contradiction
      | @step _ b _ _ _ _ _ r =>
        have e := r.initial
        unfold weight at e
        rw [pair_parity (by omega),b1,b0] at e
        omega
    exact bad y f0 f1 f2 rest

variable {x a : Nat → Nat}

theorem signature {n : Nat} (size : k=width n)
    (step : ∀ i, x (i+1)=nextLow (2^k) (x i) (a i))
    (legal : ∀ i, a (2*i)<2 ∧ (a (2*i) ≠ 0 ∨ delta (2^k) (x (2*i))=false)
        ∧ a (2*i+1)=0)
    (start : 3*x 0+26=2^k) (fixed : ∀ i<10, a (2*i)=SmallMachineLaunch133.control i) :
    tally (parity x) 0 (k+19)=k+10 ∧
    (∀ i<5, bit (x (k+19)) i=bit 5397488 (19+i)) := by
  have hk : 25≤k := by rw [size,width]; omega
  obtain ⟨c6,c24,init⟩ := row24 hk step legal start fixed
  have h := SmallMachineAfter.after_odd step (by omega) c24
  have eq : (x k+1)%2^24=5397489 := by rw [h.2,size,period]
  have low : x k%2^24=5397488%2^24 := by
    have aux := congrArg (fun v => (v+(2^24-1))%2^24) eq
    dsimp only at aux
    rw [Nat.mod_add_mod,show x k+1+(2^24-1)=x k+2^24 by omega,Nat.add_mod_right] at aux
    exact aux
  have transfer (i : Nat) (hi : i<24) : x (k+i)%2=bit 5397488 i := by
    have same := congrArg (·%2^(i+1)) low
    dsimp only at same
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hi),
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hi)] at same
    rw [before step _ _ (by omega)]
    exact (actual_bit (k:=k) (t:=i) (x:=x k) 0 (by omega) rfl).symm.trans
      (actual_bit 0 (by omega) same)
  constructor
  · have od := (SmallMachineAfter.after_odd step (by omega) c6).1
    have ones (j : Nat) (bound : 6+j≤k) : tally (parity x) 6 j=j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [tally,ih (by omega),parity,od _ (by omega) (by omega)]
    have s := split_tally (parity x) 6 (k-6)
    rw [Nat.add_sub_of_le (by omega),init,ones _ (by omega)] at s
    have tail (j : Nat) (bound : j≤19) :
        tally (parity x) k j=tally (bit 5397488) 0 j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [tally,tally,ih (by omega),parity,transfer j (by omega),Nat.zero_add]
    rw [split_tally,s,tail 19 (by decide),show tally (bit 5397488) 0 19=14 by decide +kernel]
    omega
  · intro i hi
    rw [← before step (k+19) i (by omega),Nat.add_assoc]
    exact transfer _ (by omega)

theorem overdraft {n : Nat} (size : k=width n)
    (step : ∀ i, x (i+1)=nextLow (2^k) (x i) (a i))
    (legal : ∀ i, a (2*i)<2 ∧ (a (2*i) ≠ 0 ∨ delta (2^k) (x (2*i))=false)
        ∧ a (2*i+1)=0)
    (start : 3*x 0+26=2^k) (fixed : ∀ i<10, a (2*i)=SmallMachineLaunch133.control i)
    (load : Path (2^k) 0 (x 0) (-(↑(k/2 : Nat) : Int))) :
    Path (2^k) 0 (x (k+19)) 1 ∧ ¬Protected (2^k) 0 (x (k+19)) 1 := by
  obtain ⟨h,e⟩ := signature size step legal start fixed
  have large : 25≤k ∧ k%2=1 := by rw [size,width]; omega
  constructor
  · have p := load.append (weighed step (by omega) legal (k/2+10))
    rw [show 2*(k/2+10)=k+19 by omega,h,
      show -(↑(k/2 : Nat) : Int)+(↑(k+10 : Nat)-↑(k/2+10 : Nat))=1 by omega] at p
    exact p
  · apply no_funds (by omega)
    rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide)]
    decide +kernel

theorem family (n : Nat) :
    ∃ y, Path (2^width n) 0 y 1 ∧ ¬Protected (2^width n) 0 y 1 := by
  obtain ⟨x,a,p,s,st,l,f⟩ := SmallMachineLaunch133.attainable
    (show 25≤width n by unfold width; omega) (by unfold width; omega)
  exact ⟨_,overdraft rfl st l s f p⟩

end SmallMachineOverdraft
