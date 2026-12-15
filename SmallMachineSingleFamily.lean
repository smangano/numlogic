import SmallMachineSingleStart

/-!
# A uniform optimal route to residue zero

For widths 6m and 6m+3 with m positive, start at 9x+10=Q and
9x+10=8Q respectively. The first two controls are 01 and 10 respectively.
Both cases land at 5Q/16. Each later control is one.
-/
namespace SmallMachineSingleFamily
open SmallMachineSingle SmallMachineSingleTime SmallMachineThin SmallMachineProgram
open SmallMachineSpacing SmallMachinePairCarry SmallMachineReserve SmallMachineFiveArithmetic

variable {k x a n : Nat} {w : List Nat}

/-- The same word witnesses the length and every intermediate budget. -/
inductive Route (k : Nat) : Nat → List Nat → Prop
  | nil (z : size k 0≤cap k) : Route k 0 []
  | cons {x a w} (lt : x<2^k) (cost : size k x≤cap k) (b : a<2)
      (g : a≠0 ∨ delta (2^k) x=false)
      (tail : Route k (pair (2^k) x a) w) : Route k x (a::w)

theorem Route.sound (t : Route k x w) : Steps k x w 0 ∧ Capped k (cap k) x 0 := by
  induction t with
  | nil z => exact ⟨.stop (Nat.pow_pos (by decide)),.stop (Nat.pow_pos (by decide)) z⟩
  | cons l c b g _ ih => exact ⟨.step l b g ih.1,.step l c b g ih.2⟩

private theorem odd {z} (h : z%2=1) : rule false z=(3*z+1)/2 := by
  have t := shortcut (z/2)
  rw [show 2*(z/2)+1=z by omega] at t
  omega

theorem zero (k : Nat) : size k 0=0 := by
  have b (i : Nat) : bit 0 i=0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact ih
  have c (i : Nat) : count 0 (k%2) i=0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [count,ih,b]
  simp [size,c,forced,delta]

private theorem multiple (hk : 6≤k) : 2^k%16=0 :=
  Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 4≤k by omega))

private theorem finish (hk : 6≤k) (eq : 3*x+2^(k%2)=2^k) :
    pair (2^k) x 1=0 := by
  have d := multiple hk
  have z : 0<2^k := Nat.pow_pos (by decide)
  simp only [pair,nextLow,Nat.mul_one,Nat.mul_zero,Nat.add_zero]
  rcases Nat.mod_two_eq_zero_or_one k with e|e
  · rw [e,Nat.pow_zero] at eq
    rw [odd (z:=x) (by omega),show (3*x+1)/2+2^k/2=2^k by omega,Nat.mod_self]
    exact Nat.zero_mod _
  · rw [e,Nat.pow_one] at eq
    rw [show rule false x=x/2 by rw [rule,if_pos (by omega)],Nat.mod_eq_of_lt (show x/2+2^k/2<2^k by omega),odd (by omega),
        show (3*(x/2+2^k/2)+1)/2=2^k by omega,Nat.mod_self]

/-- Run backward from the known last state. Before the last pair the
states in this suffix have two even ticks, so the count cannot decrease. -/
theorem tail (hk : 6≤k) (eq : 3*x+2^(k%2)*4^n=2^k) :
    size k x≤1 ∧ Route k x (List.replicate (n+1) 1) := by
  induction n generalizing x with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at eq
    have pos : 0<2^(k%2) := Nat.pow_pos (by decide)
    have high : 16≤2^k := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤k by omega)
    have p := finish hk eq
    have b := balance (k:=k) (by omega) x 1
    rw [p,zero] at b
    have q := SmallMachineMinimize.bit_le x 1
    have g : forced k x=0 := by
      rw [forced,delta,decide_eq_false (by omega)]
      rfl
    have c : size k x≤1 := by omega
    refine ⟨c,.cons (by omega) (by unfold cap; omega) (by decide) (.inl (by decide)) ?_⟩
    rw [p]
    exact .nil (by rw [zero]; omega)
  | succ n ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at eq
    have d := multiple hk
    have z : 0<2^k := Nat.pow_pos (by decide)
    have e : x%2=0 := by omega
    have p : pair (2^k) x 1=(x+2^k)/4 := by
      simp only [pair,nextLow,Nat.mul_one,Nat.mul_zero,Nat.add_zero]
      rw [show rule false x=x/2 by rw [rule,if_pos e],Nat.mod_eq_of_lt (show x/2+2^k/2<2^k by omega),rule,if_pos (by omega),
          Nat.mod_eq_of_lt (by omega)]
      omega
    have q : bit x 1=0 := by
      rw [bit,rule,if_pos e,bit]
      omega
    have b := balance (k:=k) (by omega) x 1
    have g := forced_le k x
    rw [p] at b
    obtain ⟨m,r⟩ := ih (x:=(x+2^k)/4) (by omega)
    have c : size k x≤1 := by omega
    refine ⟨c,?_⟩
    rw [List.replicate_succ]
    exact .cons (by omega) (by unfold cap; omega) (by decide)
      (.inl (by decide)) (by rw [p]; exact r)

def word (k : Nat) := k%2 :: (1-k%2) :: List.replicate (k/2-1) 1

theorem length (hk : 6≤k) : (word k).length=k/2+1 := by
  simp only [word,List.length_cons,List.length_replicate]
  omega

private theorem first (hk : 6≤k)
    (f : (k%2=0 ∧ 9*x+10=2^k) ∨ (k%2=1 ∧ 9*x+10=8*2^k)) :
    let y := pair (2^k) x (k%2)
    x%2=0 ∧ bit x 1=1 ∧
    ((k%2=0 ∧ 4*(3*y+1)=2^k) ∨ (k%2=1 ∧ 4*(3*y+1)=5*2^k)) := by
  have d := multiple hk
  have l : 0<2^k := Nat.pow_pos (by decide)
  have e : rule false x=x/2 := by rw [rule,if_pos (by omega)]
  refine ⟨by omega,by rw [bit,e,bit]; omega,?_⟩
  have even : x%2=0 := by omega
  have small : nextLow (2^k) x (k%2)=x/2+2^k/2*(k%2) := by
    rw [nextLow,e,Nat.mod_eq_of_lt]
    rcases f with ⟨i,h⟩|⟨i,h⟩ <;> simp only [i,Nat.mul_zero,Nat.mul_one] <;> omega
  rw [pair,small,nextLow,Nat.mul_zero,Nat.add_zero]
  rcases f with ⟨i,h⟩|⟨i,h⟩
  · left; refine ⟨i,?_⟩
    simp only [i,Nat.mul_zero,Nat.add_zero]
    rw [odd (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · right; refine ⟨i,?_⟩
    simp only [i,Nat.mul_one]
    rw [odd (by omega)]
    generalize ht : (3*(x/2+2^k/2)+1)/2=t
    have r : 4*(3*t+1)=17*2^k := by omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

private theorem second {y} (hk : 6≤k)
    (f : (k%2=0 ∧ 4*(3*y+1)=2^k) ∨ (k%2=1 ∧ 4*(3*y+1)=5*2^k)) :
    pair (2^k) y (1-k%2)=5*2^k/16 := by
  have z : 0<2^k := Nat.pow_pos (by decide)
  have d := multiple hk
  have e : nextLow (2^k) y (1-k%2)=5*2^k/8 := by
    rw [nextLow,odd (by omega)]
    rcases f with ⟨i,h⟩|⟨i,h⟩
    · rw [i,show 1-0=1 by decide,Nat.mul_one,Nat.mod_eq_of_lt (by omega)]; omega
    · rw [i,Nat.sub_self,Nat.mul_zero,Nat.mod_eq_of_lt (by omega)]; omega
  rw [pair,e,nextLow,Nat.mul_zero,Nat.add_zero,rule,if_pos (by omega),
      Nat.mod_eq_of_lt (by omega)]
  omega

theorem common (hk : 6≤k) : Route k (5*2^k/16) (List.replicate (k/2-1) 1) := by
  have t : 2^(k%2)*4^(k/2-2)*16=2^k := by
    rw [show (4:Nat)=2^2 by decide,show (16:Nat)=2^4 by decide,← Nat.pow_mul,
        ← Nat.pow_add,← Nat.pow_add,show k%2+2*(k/2-2)+4=k by omega]
  rw [show k/2-1=k/2-2+1 by omega]
  exact (tail hk (x:=5*2^k/16) (n:=k/2-2) (by omega)).2

theorem upper (hk : 6≤k) (sz : size k x=1)
    (f : (k%2=0 ∧ 9*x+10=2^k) ∨ (k%2=1 ∧ 9*x+10=8*2^k)) :
    Route k x (word k) := by
  obtain ⟨e,q,s⟩ := first hk f
  have z : 0<2^k := Nat.pow_pos (by decide)
  have g : delta (2^k) x=false := by simp [delta,e]
  have m : forced k (pair (2^k) x (k%2))=0 := by
    rw [forced,delta,decide_eq_false (by omega)]; rfl
  have b := balance (k:=k) (by omega) x (k%2)
  have t := SmallMachineMinimize.bit_le (x+2^k*(k%2)) k
  have c : size k (pair (2^k) x (k%2))≤cap k := by
    unfold cap
    unfold delayedBit at b
    omega
  refine .cons (by omega) (by unfold cap; omega) (by omega) (.inr g)
    (.cons (by omega) c (by omega) (.inr ?_) ?_)
  · rw [delta,decide_eq_false (by omega)]
  · rw [second hk s]
    exact common hk

def Optimal (k x : Nat) : Prop :=
  x<2^k ∧ size k x=1 ∧ (word k).length=k/2+1 ∧ Route k x (word k) ∧
  ∀ w y, Steps k x w y → size k y=0 → k/2<w.length

theorem optimal (hk : 6≤k)
    (f : (k%2=0 ∧ 9*x+10=2^k) ∨ (k%2=1 ∧ 9*x+10=8*2^k)) :
    Optimal k x := by
  obtain ⟨lt,sz,h⟩ := SmallMachineSingleStart.start hk f
  exact ⟨lt,sz,length hk,upper hk sz f,fun _ _ p e => wait (by omega) sz h p e⟩

private theorem divisible (m : Nat) : 2^(6*m)%9=1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]

/-- These starts attain the first possible time after the gap, even
with the stronger target of reaching the zero residue. -/
theorem families (m : Nat) (hm : 0<m) :
    Optimal (6*m) ((2^(6*m)-10)/9) ∧
    Optimal (6*m+3) ((8*2^(6*m+3)-10)/9) := by
  have b : 64≤2^(6*m) := Nat.pow_le_pow_right (by decide : 0<2) (show 6≤6*m by omega)
  have d := divisible m
  have c : 8*2^(6*m+3)=2^(6*(m+1)) := by
    rw [Nat.mul_succ,Nat.pow_add,Nat.pow_add]; omega
  have t := divisible (m+1)
  rw [← c] at t
  have z : 8*2^(6*m+3)≥64 := by rw [Nat.pow_add]; omega
  exact ⟨optimal (by omega) (.inl ⟨by omega,by omega⟩),
         optimal (by omega) (.inr ⟨by omega,by omega⟩)⟩

end SmallMachineSingleFamily
