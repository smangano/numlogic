import SmallMachineOddBudget
import SmallMachineTwoLoops

/-!
# Reverse tests at a passing encounter

The last pair of a return has a restricted inverse. At even widths the
last pair of A is uniquely determined by its endpoint. At odd widths
there is at most one predecessor per first parity, and the existence of
any predecessor restricts both the range and the residue modulo three.
-/
namespace SmallMachineInverse
open SmallMachineSingle SmallMachineReturnWord SmallMachineTwoLoops
open SmallMachineReturnFork SmallMachineSpacing SmallMachineReserve
open SmallMachineProgram SmallMachinePairCarry SmallMachineFiveArithmetic

variable {Q k a x y z : Nat}

private theorem modThree (k : Nat) : (2^k)%3=1+k%2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih]; rcases Nat.mod_two_eq_zero_or_one k with e|e <;> rw [e] <;> omega

private theorem evenRule (e : x%2=0) : rule false x=x/2 := by
  rw [rule,if_pos e]

private theorem oddRule (o : x%2=1) : rule false x=(3*x+1)/2 := odd_rule o

/-- Every high output of a pair came from a non-wrapping odd middle. -/
theorem high (h : 0<Q) (x a : Nat) (hi : Q≤2*pair Q x a) :
    pair Q x a%3=2 := by
  let m := nextLow Q x a
  have lt : m<Q := Nat.mod_lt _ h
  have e : pair Q x a=rule false m%Q := by simp [pair,nextLow,m]
  rw [e] at hi ⊢
  rcases Nat.mod_two_eq_zero_or_one m with u|u
  · rw [evenRule u,Nat.mod_eq_of_lt (by omega)] at hi
    omega
  rw [oddRule u] at hi ⊢
  by_cases b : (3*m+1)/2<Q
  · rw [Nat.mod_eq_of_lt b]; omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hi
  omega

private theorem middleEven (h : 0<Q) (e : nextLow Q x a%2=0) :
    2*pair Q x a=nextLow Q x a ∧ 2*pair Q x a<Q := by
  have lt : nextLow Q x a<Q := Nat.mod_lt _ h
  rw [pair,nextLow,Nat.mul_zero,Nat.add_zero,evenRule e,
      Nat.mod_eq_of_lt (by omega)]
  omega

/-- Possible even-width parents for a final pair of type 01. -/
def EvenIn (Q x y : Nat) :=
  x<Q ∧ ((y%3=1 ∧ 2*y<Q ∧ 3*x+2=4*y+Q) ∨
          (y%3=2 ∧ (3*x+2=4*y ∨ 3*x+2+3*Q=4*y)))

private theorem middleOdd (h : 0<Q) (q : Q%3=1) (e : nextLow Q x a%2=1) :
    let m := nextLow Q x a
    let y := pair Q x a
    (y%3=1 ∧ 2*y<Q ∧ 3*m+1=2*y+2*Q) ∨ (y%3=2 ∧ 3*m+1=2*y) := by
  let m := nextLow Q x a
  have lt : m<Q := Nat.mod_lt _ h
  have u : pair Q x a=rule false m%Q := by simp [pair,nextLow,m]
  dsimp only
  rw [u,oddRule (show m%2=1 from e)]
  change m%2=1 at e
  unfold m at *
  by_cases b : (3*nextLow Q x a+1)/2<Q
  · rw [Nat.mod_eq_of_lt b]; right; omega
  rw [Nat.mod_eq_sub_mod (show Q≤(3*nextLow Q x a+1)/2 by omega),
      Nat.mod_eq_of_lt (show (3*nextLow Q x a+1)/2-Q<Q by omega)]
  left; omega

theorem even_inverse (q : Q%3=1) (two : Q%2=0) (lt : x<Q) (w : a<2)
    (p : x%2=0) (m : nextLow Q x a%2=1) : EvenIn Q x (pair Q x a) := by
  have odd := middleOdd (by omega) q m
  dsimp only at odd
  have eq : 2*nextLow Q x a=x ∨ 2*nextLow Q x a=x+Q := by
    rw [nextLow,evenRule p]
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero] <;>
      rw [Nat.mod_eq_of_lt (by omega)] <;> omega
  unfold EvenIn
  omega

theorem even_unique (u : EvenIn Q x y) (v : EvenIn Q z y) : x=z := by
  unfold EvenIn at *
  omega

/-- Test the preceding pair too. The only y≡1 case left at or
above one eighth of Q lies on a single progression modulo nine. -/
theorem even_filter (two : Q%2=0) (u : EvenIn Q x y) (hi : Q≤2*x → x%3=2) :
    y%3≠0 ∧ (y%3=1 → 2*y<Q ∧ (Q≤8*y → (4*y+Q)%9=8)) := by
  rcases u.2 with ⟨one,lo,e⟩|⟨two,_⟩
  · refine ⟨by omega,fun _ => ⟨lo,fun bound => ?_⟩⟩
    have h := hi (by omega)
    rw [←e]
    omega
  omega



/-- At odd width a regular pair starts below Q/2 and has even middle. -/
def OddIn (Q x y : Nat) :=
  2*x<Q ∧ 2*y<Q ∧ ((x%2=0 ∧ (x=4*y ∨ x+Q=4*y)) ∨
    (x%2=1 ∧ (3*x+1=4*y ∨ 3*x+1+Q=4*y ∨ 3*x+1=4*y+Q)))

theorem odd_inverse (two : Q%2=0) (lt : 2*x<Q) (w : a<2)
    (m : nextLow Q x a%2=0) : OddIn Q x (pair Q x a) := by
  have ⟨e,lo⟩ := middleEven (by omega) m
  refine ⟨lt,lo,?_⟩
  rcases Nat.mod_two_eq_zero_or_one x with p|p
  · refine Or.inl ⟨p,?_⟩
    rw [nextLow,evenRule p] at e
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero] at e <;>
      rw [Nat.mod_eq_of_lt (by omega)] at e <;> omega
  refine Or.inr ⟨p,?_⟩
  rw [nextLow,oddRule p] at e
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
  · simp only [Nat.mul_zero,Nat.add_zero] at e
    rw [Nat.mod_eq_of_lt (by omega)] at e
    omega
  simp only [Nat.mul_one] at e
  by_cases b : (3*x+1)/2+Q/2<Q
  · rw [Nat.mod_eq_of_lt b] at e; omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at e
  omega

theorem odd_unique (q : Q%3=2) (u : OddIn Q x y) (v : OddIn Q z y)
    (same : x%2=z%2) : x=z := by
  unfold OddIn at *
  omega

theorem odd_filter (q : Q%3=2) (u : OddIn Q x y) :
    2*y<Q ∧ (Q≤8*y → 4*y<Q → y%3=1) ∧ (3*Q≤8*y → y%3=0) := by
  unfold OddIn at *
  omega



private theorem last_step (k n x : Nat) : run k (n+1) x=play k (run k n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [run,ih]; rfl

private def first (k x : Nat) (b : Bool) :=
  pair (2^k) x (if b then 1-wire k x else wire k x)

/-- The entrance of the penultimate pair in the specified move. -/
def prior (k x : Nat) (b : Bool) :=
  run k (L k-3-b.toNat) (first k x b)

/-- The entrance of the last pair. -/
def parent (k x : Nat) (b : Bool) := play k (prior k x b)

theorem final_pair (hk : 7≤k) (x : Nat) (b : Bool) : move k b x=play k (parent k x b) := by
  have len : 4≤L k := by unfold L; omega
  cases b
  · change run k (L k) x=play k (play k (run k (L k-3) (play k x)))
    conv => lhs; rw [show L k=L k-3+1+1+1 by omega,run,last_step,last_step]
  · change run k (L k-2) (change k x)=play k (play k (run k (L k-3-1) (change k x)))
    conv => lhs; rw [show L k-2=L k-3-1+1+1 by omega,last_step,last_step]

private theorem at_prior (hk : 7≤k) (x : Nat) (b : Bool) :
    bit (prior k x b) 1=bit x (2*(L k-2-b.toNat)+1) := by
  have z : b.toNat≤1 := by cases b <;> decide
  unfold prior first L
  rw [SmallMachineSingle.transport (by omega) _ _ _ (by omega),
      shift_bit (by omega) _ _ _ (by omega),if_neg (by omega)]
  congr 1
  omega

private theorem at_parent (hk : 7≤k) (x : Nat) (b : Bool) (i : Nat) (room : 2*(L k-1-b.toNat)+i<k) :
    bit (parent k x b) i=bit x (2*(L k-1-b.toNat)+i) := by
  have z : b.toNat≤1 := by cases b <;> decide
  have len : 4≤L k := by unfold L; omega
  rw [parent,prior,← last_step,SmallMachineSingle.transport (by omega) _ _ _ (by omega),
      first,shift_bit (by omega) _ _ _ (by omega),if_neg (by omega)]
  congr 1
  omega

private theorem at_end (hk : 7≤k) (o : k%2=1) (c : candidate k x) :
    bit (parent k x false) 1=0 := by
  change bit (play k (run k (L k-3) (play k x))) 1=0
  rw [←last_step,SmallMachineSingle.transport (by omega) _ _ _ (by unfold L; omega),
      show 2*(L k-3+1)+1=k-2 by unfold L; omega,play,inserted (by omega),
      delay_formula _ _ _ (lawful _ _).1,free_wire (SmallMachineOddBudget.free (by omega) c).1,
      if_pos rfl]


theorem odd_arrival (hk : 7≤k) (o : k%2=1) (c : candidate k x) (b : Bool) :
    OddIn (2^k) (parent k x b) (move k b x) := by
  have z : b.toNat≤1 := by cases b <;> decide
  have p : bit (prior k x b) 1=0 := by
    rw [at_prior hk,←o]
    exact SmallMachineTop.blank (by omega) c _ (by unfold L; omega) (by unfold L; omega)
  have m : bit (parent k x b) 1=0 := by
    cases b
    · exact at_end hk o c
    · rw [at_parent hk _ _ _ (by unfold L; simp; omega)]
      conv => lhs; arg 2; rhs; rw [←o]
      exact SmallMachineTop.blank (by omega) c _ (by unfold L; simp; omega)
        (by unfold L; simp; omega)
  rw [final_pair hk,play]
  apply odd_inverse (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 1≤k by omega)))
    _ (lawful _ _).1 ((pair_parity (by omega) _ _).trans m)
  exact (middleEven (Nat.two_pow_pos k) ((pair_parity (by omega) _ _).trans p)).2

theorem odd_endpoint (hk : 7≤k) (o : k%2=1) (c : candidate k x) (b : Bool) :
    let y := move k b x
    2*y<2^k ∧ (2^k≤8*y → 4*y<2^k → y%3=1) ∧ (3*2^k≤8*y → y%3=0) :=
  odd_filter (by rw [modThree,o]) (odd_arrival hk o c b)

theorem even_arrival (hk : 7≤k) (e : k%2=0) (c : candidate k x)
    (ca : survives k (A k x)=true) (cb : survives k (B k x)=true) :
    EvenIn (2^k) (parent k x false) (A k x) := by
  have p : parent k x false%2=0 := by
    rw [←bit.eq_1,at_parent hk _ _ _ (by unfold L; simp; omega)]
    conv => lhs; arg 2; rhs; rw [←e]
    exact SmallMachineTop.blank (by omega) c _ (by unfold L; simp; omega)
      (by unfold L; simp; omega)
  have m : bit (parent k x false) 1=1 := by
    rw [at_parent hk _ _ _ (by unfold L; simp; omega),
        show 2*(L k-1-Bool.toNat false)+1=k-1 by unfold L; simp; omega]
    exact (even_arms (by omega) e ca cb).2
  change EvenIn (2^k) (parent k x false) (move k false x)
  rw [final_pair hk,play]
  apply even_inverse (by rw [modThree,e])
    (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 1≤k by omega))) _ (lawful _ _).1 p
    ((pair_parity (by omega) _ _).trans m)
  exact Nat.mod_lt _ (Nat.two_pow_pos k)

theorem even_endpoint (hk : 7≤k) (e : k%2=0) (c : candidate k x)
    (ca : survives k (A k x)=true) (cb : survives k (B k x)=true) :
    let y := A k x
    y%3≠0 ∧ (y%3=1 → 2*y<2^k ∧ (2^k≤8*y → (4*y+2^k)%9=8)) :=
  even_filter (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 1≤k by omega)))
    (even_arrival hk e c ca cb) (high (Nat.two_pow_pos k) _ _)


/-- Read the last move of any passing nonempty word. -/
theorem arrival (hk : 5≤k) (s : Small k x) {w : List Bool} (n : w≠[])
    (p : passes k w x=true) : ∃ z b, candidate k z ∧ target k w x=move k b z := by
  induction w generalizing x with
  | nil => contradiction
  | cons b w ih =>
    rw [passes,Bool.and_eq_true] at p
    cases w with
    | nil => exact ⟨x,b,alive hk s p.1,rfl⟩
    | cons u v => exact ih (step hk s p.1 b) (by simp) p.2

private theorem short5 (c : candidate 5 x) (s : survives 5 x=true) : False := by
  have h : ∀ i : Fin 32, ¬ (SmallMachineThin.size 5 i=1 ∧ bit i 1=1 ∧ bit i 2=1 ∧
      survives 5 i=true) := by decide +kernel
  exact h ⟨x,c.1⟩ ⟨c.2.1,c.2.2.1,c.2.2.2,s⟩

private theorem short6 (c : candidate 6 x) (s : survives 6 x=true) (b : survives 6 (B 6 x)=true) :
    False := by
  have h : ∀ i : Fin 64, ¬ (SmallMachineThin.size 6 i=1 ∧ bit i 1=1 ∧ bit i 2=1 ∧
      survives 6 i=true ∧ survives 6 (B 6 i)=true) := by decide +kernel
  exact h ⟨x,c.1⟩ ⟨c.2.1,c.2.2.1,c.2.2.2,s,b⟩

/-- The odd-width tests apply to every return, even without a full trap. -/
theorem odd_return (hk : 5≤k) (o : k%2=1) (s : Small k x)
    {w : List Bool} (n : w≠[]) (p : passes k w x=true) (t : target k w x=x) :
    2*x<2^k ∧ (2^k≤8*x → 4*x<2^k → x%3=1) ∧ (3*2^k≤8*x → x%3=0) := by
  have big : 7≤k := by
    by_cases e : k=5
    · subst k
      cases w with
      | nil => contradiction
      | cons b w =>
        rw [passes,Bool.and_eq_true] at p
        exact False.elim (short5 (alive hk s p.1) p.1)
    omega
  obtain ⟨z,b,c,r⟩ := arrival hk s n p
  rw [←t,r]
  exact odd_endpoint big o c b

theorem odd_fork (hk : 5≤k) (o : k%2=1) (f : Fork k x) :
    2*x<2^k ∧ (2^k≤8*x → 4*x<2^k → x%3=1) ∧ (3*2^k≤8*x → x%3=0) := by
  obtain ⟨w,t,p⟩ := f.2 false
  exact odd_return hk o f.1 (by simp) p t

theorem even_trap (hk : 5≤k) (e : k%2=0) (a : Avoids k x) :
    let y := A k x
    y%3≠0 ∧ (y%3=1 → 2*y<2^k ∧ (2^k≤8*y → (4*y+2^k)%9=8)) := by
  obtain ⟨c,s,sa,sb⟩ := closed_avoids hk x a
  have ca : survives k (A k x)=true := sa.2 []
  have cb : survives k (B k x)=true := sb.2 []
  have big : 7≤k := by
    by_cases h : k=6
    · subst k
      exact False.elim (short6 c s cb)
    omega
  exact even_endpoint big e c ca cb


/-- The two outer subintervals with a compulsory odd inverse also
fix a second ternary digit once the previous pair is used. -/
theorem odd_second (q : Q%3=2) (big : 8≤Q) (u : OddIn Q x y) (v : OddIn Q z x) :
    (Q≤8*y → 16*y<3*Q → y%9=1) ∧
    (3*Q≤8*y → 16*y<7*Q → (4*y)%9=(Q+4)%9) := by
  have h := (odd_filter q v).2.1
  unfold OddIn at u
  constructor
  · intro a b
    have e : 3*x+1=4*y := by omega
    have := h (by omega) (by omega)
    omega
  intro a b
  have e : 3*x+1+Q=4*y := by omega
  have := h (by omega) (by omega)
  omega

private theorem prior_low (hk : 9≤k) (o : k%2=1) (c : candidate k x) (b : Bool) :
    2*prior k x b<2^k := by
  have z : b.toNat≤1 := by cases b <;> decide
  have q : bit (run k (L k-4-b.toNat) (first k x b)) 1=0 := by
    unfold first L
    rw [SmallMachineSingle.transport (by omega) _ _ _ (by omega),
        shift_bit (by omega) _ _ _ (by omega),if_neg (by omega),
        show 2+(2*((k+1)/2-4-b.toNat)+1)=2*((k+1)/2-3-b.toNat)+k%2 by omega]
    exact SmallMachineTop.blank (by omega) c _ (by omega) (by omega)
  rw [prior,show L k-3-b.toNat=L k-4-b.toNat+1 by unfold L; omega,last_step]
  exact (middleEven (Nat.two_pow_pos k) ((pair_parity (by omega) _ _).trans q)).2

theorem odd_previous (hk : 9≤k) (o : k%2=1) (c : candidate k x) (b : Bool) :
    OddIn (2^k) (prior k x b) (parent k x b) := by
  have z : b.toNat≤1 := by cases b <;> decide
  have p : bit (prior k x b) 1=0 := by
    rw [at_prior (by omega),←o]
    exact SmallMachineTop.blank (by omega) c _ (by unfold L; omega) (by unfold L; omega)
  exact odd_inverse (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 1≤k by omega)))
    (prior_low hk o c b) (lawful _ _).1 ((pair_parity (by omega) _ _).trans p)

theorem odd_return9 (hk : 9≤k) (o : k%2=1) (s : Small k x)
    {w : List Bool} (n : w≠[]) (p : passes k w x=true) (t : target k w x=x) :
    (2^k≤8*x → 16*x<3*2^k → x%9=1) ∧
    (3*2^k≤8*x → 16*x<7*2^k → (4*x)%9=(2^k+4)%9) := by
  obtain ⟨z,b,c,r⟩ := arrival (by omega) s n p
  rw [←t,r]
  exact odd_second (by rw [modThree,o]) (Nat.pow_le_pow_right (by decide : 0<2) (show 3≤k by omega))
    (odd_arrival (by omega) o c b) (odd_previous hk o c b)


theorem high_return (hk : 5≤k) (s : Small k x)
    {w : List Bool} (n : w≠[]) (p : passes k w x=true) (t : target k w x=x)
    (hi : 2^k≤2*x) : x%3=2 := by
  obtain ⟨z,b,_,r⟩ := arrival hk s n p
  rw [←t,r] at hi ⊢
  have len : 3≤L k := by unfold L; omega
  cases b
  · change 2^k≤2*A k z at hi
    change A k z%3=2
    rw [A,show L k=L k-1+1 by omega,last_step] at hi ⊢
    exact high (Nat.two_pow_pos k) _ _ hi
  · change 2^k≤2*B k z at hi
    change B k z%3=2
    rw [B,show L k-2=L k-3+1 by omega,last_step] at hi ⊢
    exact high (Nat.two_pow_pos k) _ _ hi

/-- The parity needed to invert A at odd width is visible at B. -/
theorem sibling_parity (hk : 7≤k) (o : k%2=1) (x : Nat) :
    parent k x false%2=B k x%2 := by
  rw [←bit.eq_1,at_parent hk _ _ _ (by unfold L; simp; omega),
      ←bit.eq_1 (B k x), B,SmallMachineSingle.transport (by omega) _ _ _ (by unfold L; omega),
      change,shift_bit (by omega) _ _ _ (by unfold L; omega),if_neg (by unfold L; omega)]
  congr 1
  unfold L
  simp
  omega

theorem sibling_unique (hk : 7≤k) (o : k%2=1) (c : candidate k x)
    (v : OddIn (2^k) z (A k x)) (p : z%2=B k x%2) :
    parent k x false=z :=
  odd_unique (by rw [modThree,o]) (odd_arrival hk o c false) v
    ((sibling_parity hk o x).trans p.symm)

/-- A restriction on the two children together, even when their tests fail. -/
theorem sibling_ranges (hk : 7≤k) (o : k%2=1) (c : candidate k x) :
    let y := A k x
    let z := B k x
    (z%2=0 → 8*y<2^k ∨ (2^k≤4*y ∧ 8*y<3*2^k)) ∧
    (z%2=1 → (y%3=0 → 2^k≤4*y) ∧ (y%3=1 → 8*y<3*2^k) ∧ (y%3=2 → 8*y<2^k)) := by
  have h : OddIn (2^k) (parent k x false) (A k x) := odd_arrival hk o c false
  have q : 2^k%3=2 := by rw [modThree,o]
  have e := sibling_parity hk o x
  unfold OddIn at h
  dsimp only
  omega

theorem recurrent_odd (hk : 9≤k) (o : k%2=1) (a : Avoids k x) (r : Recurrent k x) :
    let Q := 2^k
    2*x<Q ∧ (Q≤8*x → 4*x<Q → x%3=1) ∧ (3*Q≤8*x → x%3=0) ∧
      (Q≤8*x → 16*x<3*Q → x%9=1) ∧ (3*Q≤8*x → 16*x<7*Q → (4*x)%9=(Q+4)%9) := by
  obtain ⟨v,t⟩ := r [false]
  have e : target k (false::v) x=x := t
  obtain ⟨lo,m,h⟩ := odd_return (by omega) o a.1 (by simp) (a.2 _) e
  exact ⟨lo,m,h,odd_return9 hk o a.1 (by simp) (a.2 _) e⟩


set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

/-- Even the last pair's uniqueness cannot extend to two pairs in
general. These A paths merge exactly one pair before the endpoint. -/
theorem merge_A :
    let x := 334612654
    let z := 299018926
    candidate 32 x ∧ candidate 32 z ∧ tree 32 2 x=true ∧ tree 32 2 z=true ∧
    prior 32 x false=4262889032 ∧ prior 32 z false=1420963010 ∧
    parent 32 x false=1065722258 ∧ parent 32 z false=1065722258 ∧
    A 32 x=799291694 ∧ A 32 z=799291694 ∧ tree 32 2 799291694=false := by
  dsimp only
  unfold candidate
  decide +kernel

/-- Opposite moves can have a common passing endpoint, too. -/
theorem merge_AB :
    let x := 42202198
    candidate 27 x ∧ tree 27 2 x=true ∧
    A 27 x=33700102 ∧ B 27 x=33700102 ∧ tree 27 2 33700102=false := by
  dsimp only
  unfold candidate
  decide +kernel

end SmallMachineInverse
