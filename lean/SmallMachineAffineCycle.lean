import SmallMachineOddBudget

/-!
# Exact affine accounting for A/B walks

The affine numerator has two additive parts. One is the contribution
of the ordinary +1 on odd ticks. The other is a signed sum of wire
inputs and modular reductions, measured in units of the modulus.
-/
namespace SmallMachineAffineCycle
open SmallMachineSingle SmallMachineProgram SmallMachineSpacing SmallMachineThin
open SmallMachinePairCarry SmallMachineDelayed SmallMachineReturnWord
open SmallMachineOddBudget SmallMachineFiveArithmetic

variable {k n x y z p q a : Nat} {b : Bool} {w : List Bool}

/-- Coefficients of 1 and Q in the additive numerator. -/
structure Additive where
  ordinary : Int
  control : Int
  deriving Repr

def zero : Additive := ⟨0,0⟩

/-- Join a prefix of n ticks to a suffix containing q odd inputs. -/
def join (n q : Nat) (u v : Additive) : Additive :=
  ⟨3^q*u.ordinary + 2^n*v.ordinary, 3^q*u.control + 2^n*v.control⟩

def Exact (k n p x y : Nat) (u : Additive) :=
  (2:Int)^n*y = 3^p*(x:Int) + u.ordinary + 2^k*u.control

theorem compose {m : Nat} {u v : Additive} (first : Exact k n p x y u)
    (second : Exact k m q y z v) :
    Exact k (n+m) (p+q) x z (join n q u v) := by
  unfold Exact at *
  rw [Int.pow_add,Int.mul_assoc,second,Int.mul_add,Int.mul_add,
    Int.mul_left_comm ((2:Int)^n) (3^q),first,Int.pow_add]
  dsimp only [join]
  grind

/-- The quotient counts wraps after the control has been added. -/
def tick (k x a : Nat) : Additive :=
  ⟨(x%2:Nat),(a:Int)-2*((rule false x + 2^k/2*a)/2^k : Nat)⟩

theorem single (hk : 1≤k) (x a : Nat) :
    Exact k 1 (x%2) x (nextLow (2^k) x a) (tick k x a) := by
  have h := Nat.mod_add_div (rule false x + 2^k/2*a) (2^k)
  have half : 2*(2^k/2)=2^k := by
    have e : 2^k%2=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hk)
    omega
  have c := congrArg (·*a) half
  simp only [Nat.mul_assoc] at c
  have t : 2*rule false x=3^(x%2)*x+x%2 := by
    rcases Nat.mod_two_eq_zero_or_one x with e|e
    · rw [e,rule,if_pos e,Nat.pow_zero]; omega
    · change 2*SmallMachineReturnFork.T x=_
      rw [e,SmallMachineReturnFork.odd_rule e,Nat.pow_one]; omega
  dsimp only [Exact,tick,nextLow]
  rw [Int.pow_one,Int.mul_sub,Int.mul_left_comm ((2:Int)^k) 2]
  rw [← show ((3^(x%2):Nat):Int)=3^(x%2) by simp,← show ((2^k:Nat):Int)=2^k by simp]
  omega

/-- The first pair takes a chosen control. Later pairs use the ordinary
rule at their actual entrance, with reductions in both ticks. -/
def block (k : Nat) : Nat → Nat → Nat → Additive
  | 0,_,_ => zero
  | n+1,x,a =>
    let m := nextLow (2^k) x a
    let y := pair (2^k) x a
    let u := join 1 (m%2) (tick k x a) (tick k m 0)
    join 2 (charge k n y (wire k y)) u (block k n y (wire k y))

theorem pairs (hk : 1≤k) (n x a : Nat) :
    Exact k (2*(n+1)) (charge k (n+1) x a) x
      (run k n (pair (2^k) x a)) (block k (n+1) x a) := by
  induction n generalizing x a with
  | zero =>
    have p := compose (single hk x a) (single hk (nextLow (2^k) x a) 0)
    simpa [run,pair,block,charge,join,zero] using p
  | succ n ih =>
    let y := pair (2^k) x a
    have p := compose (single hk x a) (single hk (nextLow (2^k) x a) 0)
    have r := compose p (ih y (wire k y))
    rw [show 2*(n+1+1)=(1+1)+2*(n+1) by omega]
    exact r

def moveTerms (k x : Nat) (b : Bool) :=
  block k (L k-b.toNat) x (if b then 1-wire k x else wire k x)

theorem edge (hk : 5≤k) (x : Nat) (b : Bool) :
    (2:Int)^length k b * move k b x = 3^paid k x b * (x:Int) +
      (moveTerms k x b).ordinary + 2^k*(moveTerms k x b).control := by
  cases b
  · simp only [length,paid,moveTerms,move,A,Bool.false_eq_true,if_false,Bool.toNat_false,Nat.sub_zero]
    rw [show L k=L k-1+1 by unfold L; omega,run]
    exact pairs (by omega : 1≤k) _ _ _
  · simp only [length,paid,moveTerms,move,B,if_true,Bool.toNat_true]
    rw [show L k-1=L k-2+1 by unfold L; omega]
    exact pairs (by omega : 1≤k) _ _ _

def terms (k : Nat) : List Bool → Nat → Additive
  | [],_ => zero
  | b::w,x =>
    let y := move k b x
    join (length k b) (spent k w y) (moveTerms k x b) (terms k w y)

theorem walk (hk : 5≤k) (w : List Bool) (x : Nat) :
    Exact k (elapsed k w) (spent k w x) x (target k w x) (terms k w x) := by
  induction w generalizing x with
  | nil => simp [Exact,elapsed,spent,terms,target,zero]
  | cons b w ih =>
    have r : Exact k (length k b) (paid k x b) x (move k b x) (moveTerms k x b) := edge hk x b
    exact compose r (ih (move k b x))

theorem cycle (hk : 5≤k) (closed : target k w x=x) :
    ((2:Int)^elapsed k w - 3^spent k w x) * x =
      (terms k w x).ordinary + 2^k*(terms k w x).control := by
  have h := walk hk w x
  rw [Exact,closed] at h
  rw [Int.sub_mul]
  omega

theorem positive (hk : 5≤k) (le : x ≤ move k b x)
    (h : (3:Int)^paid k x b * x + (moveTerms k x b).ordinary < 2^length k b * (x:Int)) :
    0 < (moveTerms k x b).control := by
  have g := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr le)
    (Int.pow_nonneg (show (0:Int) ≤ 2 by decide) (m:=length k b))
  have f := edge hk x b
  apply Int.pos_of_mul_pos_right (a:=(2:Int)^k)
  · omega
  · exact Int.pow_pos (by decide)

theorem cyclePositive (hk : 5≤k) (closed : target k w x=x)
    (h : (terms k w x).ordinary < ((2:Int)^elapsed k w - 3^spent k w x) * x) :
    0 < (terms k w x).control := by
  rw [cycle hk closed] at h
  exact Int.pos_of_mul_pos_right (by omega) (Int.pow_pos (by decide : (0:Int) < 2) (m:=k))

private def Honest (k n x a d y : Nat) :=
  (3:Int)^charge k n x a * y + (block k n x a).ordinary = 2^d*(finish y d:Int)

private theorem ruleEq (x : Nat) :
    (3:Int)^(x%2)*x + (x%2:Nat) = 2*(rule false x:Int) := by
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · rw [h,rule,if_pos h]; simp; omega
  · change _=2*(SmallMachineReturnFork.T x:Int)
    rw [h,SmallMachineReturnFork.odd_rule h,Int.pow_one]
    omega

private theorem telescope (p q s d : Nat) (x y z t : Int)
    (u v : Int)
    (h1 : (3:Int)^p*x + p = 2*y)
    (h2 : (3:Int)^q*y + q = 2*z)
    (h3 : (3:Int)^s*z + u = 2^d*t)
    (hv : v = (3:Int)^s * (3^q*p + 2*q) + 4*u) :
    (3:Int)^(p+q+s)*x + v = 2^(d+2)*t := by
  have a := congrArg (fun j => (3:Int)^s*3^q*j) h1
  have b := congrArg (fun j => (3:Int)^s*2*j) h2
  rw [Int.pow_add,Int.pow_add,Int.pow_add]
  grind

private theorem honest (hk : 5≤k) (n d x a y : Nat) (room : d≤k)
    (bounds : d≤2*n ∧ 2*n≤d+1) (same : ∀ i<d, bit x i=bit y i)
    (count : charge k n x a=ones y d) : Honest k n x a d y := by
  induction n generalizing d x a y with
  | zero =>
    have e : d=0 := by omega
    simp [Honest,e,charge,block,zero,finish]
  | succ n ih =>
    have p : x%2=y%2 := same 0 (by omega)
    by_cases short : d=1
    · have e : n=0 := by omega
      subst n d
      rw [charge,charge,ones,ones] at count
      have q : nextLow (2^k) x a%2=0 := by omega
      unfold Honest
      simpa [charge,block,join,zero,tick,finish,ones,p,q] using ruleEq y
    let m := nextLow (2^k) x a
    let t := pair (2^k) x a
    have q : m%2=rule false y%2 :=
      (SmallMachineReserve.pair_parity (k:=k) (by omega) x a).trans (same 1 (by omega))
    have low (i : Nat) (h : i<d-2) :
        bit t i=bit (rule false (rule false y)) i := by
      rw [show t=pair (2^k) x a from rfl,
        SmallMachineReserve.shift_bit (by omega) _ _ _ (by omega),if_neg (by omega),
        same (2+i) (by omega),show 2+i=i+1+1 by omega,bit,bit]
    have c : charge k n t (wire k t)=ones (rule false (rule false y)) (d-2) := by
      rw [show d=d-2+1+1 by omega,ones,ones,charge] at count
      change x%2 + m%2 + charge k n t (wire k t)=_ at count
      omega
    have h := ih _ _ _ _ (by omega) (by omega) low c
    unfold Honest at h ⊢
    rw [show d=d-2+1+1 by omega,finish,finish,charge]
    refine telescope (x%2) (m%2) (charge k n t (wire k t)) (d-2)
      y (rule false y) _ _ _ _ ?_ ?_ h ?_
    · rw [p]; exact ruleEq _
    · rw [q]; exact ruleEq _
    · rfl

/-- Removing the wire and wrap contributions leaves the ordinary
shortcut trajectory, scaled to its consumed length. The final extra
tick of A at odd width contributes no odd term. -/
theorem ordinary (hk : 5≤k) (c : candidate k x) (b : Bool) :
    (3:Int)^paid k x b * x + (moveTerms k x b).ordinary =
      2^(min (length k b) k) * (finish x (min (length k b) k):Int) := by
  have eq : paid k x b=ones x (min (length k b) k) := by
    by_cases h : length k b≤k
    · rw [Nat.min_eq_left h]
      exact exactCharge hk h _ _
    · rw [Nat.min_eq_right (by omega)]
      cases b
      · exact SmallMachineOddBudget.ordinary hk c
      · simp [length,L] at h; omega
  apply honest hk (L k-b.toNat) (min (length k b) k) x
    (if b then 1-wire k x else wire k x) x (by omega) _ (fun _ _ => rfl) eq
  unfold length L
  cases b <;> simp <;> omega

theorem displacement (hk : 5≤k) (c : candidate k x) (b : Bool) :
    (2:Int)^length k b * move k b x =
      2^(min (length k b) k) * (finish x (min (length k b) k):Int) +
      2^k*(moveTerms k x b).control := by
  rw [edge hk,ordinary hk c b]

end SmallMachineAffineCycle
