import SmallMachineReturnSieve
import SmallMachineReturnWord

/-!
# The largest possible odd count cannot persist

Count odd ticks after the first tick, so that both lifts of an odd-width
middle have the same count. Equality at the top forces an alternating
suffix. At odd width the geometry rules this out. At even width both
returns read opposite parities at tick 3.
-/
namespace SmallMachineTop
open SmallMachineSingle SmallMachineReturnSieve SmallMachineThin SmallMachineProgram
open SmallMachineSpacing SmallMachineReserve SmallMachinePairCarry
open SmallMachineFiveArithmetic SmallMachineReturnFork SmallMachineDelayed

variable {k x n t : Nat}

private theorem mod3 (n j : Nat) : (4^n*j)%3=j%3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.pow_succ',Nat.mul_assoc]; omega

private theorem countBound (n t : Nat) (h : ∀ i<n, bit t (2*i)=0) : ones t (2*n) ≤ n := by
  induction n generalizing t with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have e : t%2=0 := h 0 (by omega)
    have tail (i : Nat) (b : i<n) : bit (T (T t)) (2*i)=0 := by
      have u := h (i+1) (by omega)
      rwa [show 2*(i+1)=2*i+1+1 by omega,bit,bit] at u
    have := ih _ tail
    rw [show 2*(n+1)=2*n+1+1 by omega,ones,ones]
    unfold T at *
    omega

private theorem alt (n t : Nat) (m : 2≤t) (h : ∀ i<n, bit t (2*i)=0) :
    ones t (2*n) ≤ n ∧
    (n≤ones t (2*n) → ∃ j, t=2+4^n*j ∧ finish t (2*n)=2+3^n*j) := by
  induction n generalizing t with
  | zero =>
    exact ⟨Nat.le_refl _,fun _ => ⟨t-2,by simp; omega,by simp [finish]; omega⟩⟩
  | succ n ih =>
    have e : t%2=0 := h 0 (by omega)
    have tail (i : Nat) (b : i<n) : bit (T (T t)) (2*i)=0 := by
      have u := h (i+1) (by omega)
      rwa [show 2*(i+1)=2*i+1+1 by omega,bit,bit] at u
    have lo := countBound _ _ tail
    rw [show 2*(n+1)=2*n+1+1 by omega,ones,ones,finish,finish]
    unfold T at lo
    refine ⟨by omega,fun h => ?_⟩
    have o : rule false t%2=1 := by omega
    have v : 2≤T (T t) := by rw [odd_rule o]; omega
    obtain ⟨j,r,f⟩ := (ih _ v tail).2 (by unfold T; omega)
    have a : rule false t=t/2 := by rw [rule,if_pos e]
    change T (rule false t)=_ at r
    rw [odd_rule o,a] at r
    have m := mod3 n j
    let u := j/3
    have v : j=3*u := by unfold u; omega
    rw [v,Nat.mul_left_comm] at r f
    refine ⟨u,?_,?_⟩
    · rw [Nat.pow_succ',Nat.mul_assoc]; omega
    · rw [Nat.pow_succ',Nat.mul_assoc]; exact f

private theorem slot (p n i : Nat) (hi : i<n) : bit x (2*i+p) ≤ count x p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [count]
    by_cases b : i=n
    · subst i; omega
    have := ih (by omega)
    omega

private theorem blank (_hk : 5≤k) (c : candidate k x) (i : Nat)
    (hi : i<k/2) (le : 3≤2*i+k%2) : bit x (2*i+k%2)=0 := by
  let j := 1-k%2
  have e : j<i := by unfold j; omega
  have o : bit x (2*j+k%2)=1 := by
    unfold j
    rcases Nat.mod_two_eq_zero_or_one k with g|g
    · rw [g]; exact c.2.2.2
    · rw [g]; exact c.2.2.1
  have aux (n : Nat) (b : i<n) : 1+bit x (2*i+k%2) ≤ count x (k%2) n := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [count]
      by_cases a : i=n
      · subst n
        have t := slot (x:=x) (k%2) i j e
        omega
      have := ih (by omega)
      omega
  have := aux (k/2) hi
  have h := c.2.1
  unfold size at h
  omega

theorem odd (hk : 5≤k) (o : k%2=1) (c : candidate k x) (s : survives k x=true) :
    ones x k - x%2 ≤ k/2 := by
  let n := (k-3)/2
  have e : k-3=2*n := by unfold n; omega
  have d : 2^(k-3)=4^n := by rw [e,Nat.pow_mul]
  have b := (SmallMachineReturnFork.profile hk c).2.2
  have p (i : Nat) (hi : i<n) : bit (base k x) (2*i)=0 := by
    have u := read_low hk x (2*i+2) (by omega)
    have z := blank hk c (i+1) (by omega) (by omega)
    rw [bit,bit,show 2*i+2+1=2*(i+1)+k%2 by omega,z] at u
    exact u
  have m : base k x%3=2 := by omega
  have a := actual hk c
  rw [mass,e] at a
  by_cases w : n≤ones (base k x) (2*n)
  · obtain ⟨j,f,_⟩ := (alt _ _ (by omega) p).2 w
    have r := mod3 n j
    have pn : 0<n := by omega
    have l : 4≤4^n := Nat.pow_le_pow_right (by decide : 0<4) pn
    have z : low k x < 4*4^n := by
      rw [← d,low,show k-1=2+(k-3) by omega,Nat.pow_add]
      exact Nat.mod_lt _ (by have : 0<2^(k-3) := Nat.pow_pos (by decide); omega)
    have small : j<9 := Nat.lt_of_mul_lt_mul_left (a:=4^n) (by omega)
    rcases endpoints hk c s with ⟨g,_⟩|⟨g,_⟩ <;> rw [d] at g
    · have : j<3 := Nat.lt_of_mul_lt_mul_left (a:=4^n) (by omega)
      have : j=0 := by omega
      rw [this,Nat.mul_zero] at f
      omega
    · have : 7<j := Nat.lt_of_mul_lt_mul_left (a:=4^n) (by omega)
      omega
  omega

private theorem dense (hk : 5≤k) (ev : k%2=0) (c : candidate k x)
    (w : k/2 < ones x k - x%2) :
    bit x 3=1 ∧ mass k x=(k-4)/2+1 ∧
    ∃ j, 3*base k x+1=4+2*(4^((k-4)/2)*j) ∧ H k x=2+3^((k-4)/2)*j := by
  let n := (k-4)/2
  have e : k-3=2*n+1 := by unfold n; omega
  have p (i : Nat) (hi : i<n) : bit (T (base k x)) (2*i)=0 := by
    have u := read_low hk x (2*i+3) (by omega)
    have z := blank hk c (i+2) (by omega) (by omega)
    rw [bit,bit,bit,show 2*i+3+1=2*(i+2)+k%2 by omega,z] at u
    exact u
  have a := actual hk c
  rw [mass,e,ones] at a
  have b := countBound _ _ p
  unfold T at b
  have m : base k x%2=1 := by omega
  have u := read_low hk x 2 (by omega)
  have o : bit x 3=1 := u.symm.trans m
  have g : 3*base k x+1=2*T (base k x) := by rw [odd_rule m]; omega
  have j : T (base k x)%3=2 := by omega
  obtain ⟨i,r,f⟩ := (alt _ _ (by omega) p).2 (by unfold T; omega)
  refine ⟨o,?_,i,by rw [g,r,Nat.mul_add],?_⟩
  · rw [mass,e,ones]; unfold n at *; omega
  · rw [H,e,finish]; exact f

private theorem form (hk : 5≤k) (ev : k%2=0) (c : candidate k x)
    (s : survives k x=true) (w : k/2 < ones x k - x%2) :
    U k x=2+4*D k x ∧ W k x=2+5*D k x ∧ 4^((k-4)/2)%9=1 := by
  obtain ⟨_,a,j,g,h⟩ := dense hk ev c w
  let n := (k-4)/2
  have e : k-3=2*n+1 := by unfold n; omega
  have d : 2^(k-3)=2*4^n := by rw [e,Nat.pow_succ',Nat.pow_mul]
  have z : low k x < 8*4^n := by
    have q : 2^(k-1)=8*4^n := by rw [show k-1=2+(k-3) by omega,Nat.pow_add,d]; omega
    rw [← q,low]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  have b := (SmallMachineReturnFork.profile hk c).2.2
  have u := correction hk c s
  have o := (common_bits hk c s).1
  change V k x%2=0 at o
  have r := mod3 n j
  have pn : 0<n := by omega
  have l : 4≤4^n := Nat.pow_le_pow_right (by decide : 0<4) pn
  change 3*base k x+1=4+2*(4^n*j) at g
  change H k x=2+3^n*j at h
  have f : D k x=3*3^n := by rw [D,a,Nat.pow_succ']
  have odd : 3^n%2=1 := by
    have aux (i : Nat) : 3^i%2=1 := by
      induction i with
      | zero => decide
      | succ i ih => rw [Nat.pow_succ]; omega
    exact aux _
  rcases endpoints hk c s with ⟨y,v,t⟩|⟨y,v,t⟩ <;> rw [d] at y
  · have : j<9 := Nat.lt_of_mul_lt_mul_left (a:=4^n) (by omega)
    have t3 := mod3 n 1
    rw [Nat.mul_one] at t3
    rcases (show j=0 ∨ j=3 ∨ j=6 by omega) with i|i|i <;>
      rw [i] at g h <;> omega
  · have : j<27 := Nat.lt_of_mul_lt_mul_left (a:=4^n) (by omega)
    have : 23<j := Nat.lt_of_mul_lt_mul_left (a:=4^n) (by omega)
    have i : j=24 := by omega
    rw [i] at h g
    refine ⟨by omega,by omega,?_⟩
    change 4^n%9=1%9
    exact Nat.mod_eq_mod_iff.mpr ⟨7*4^n,low k x,by omega⟩

private theorem advance (x i j : Nat) : bit x (i+j)=bit (finish x i) j := by
  induction i generalizing x with
  | zero => simp [finish]
  | succ i ih => rw [Nat.succ_add,bit,finish,ih]

theorem arms (hk : 5≤k) (e : k%2=0) (s : survives k x=true)
    : bit (A k x) 3=bit (U k x) 3 ∧ bit (B k x) 3=bit (W k x) 1 := by
  rw [A,L,show (k+1)/2=(k+1)/2-2+1+1 by omega,run,run,
      SmallMachineSingle.transport hk _ _ _ (by omega),
      show 2*((k+1)/2-2)+3=k-1 by omega]
  rw [B,L,SmallMachineSingle.transport hk _ _ _ (by omega),
      show 2*((k+1)/2-2)+3=k-3+1+1 by omega]
  simp only [survives,Bool.and_eq_true] at s
  have t : play k (play k x)=T (M k x)%2^k := by
    rw [play,wire,s.1,if_pos rfl,pair,nextLow,Nat.mul_zero,Nat.add_zero]; rfl
  have w : bit (T (M k x)%2^k) (k-1)=bit (T (M k x)) (k-1) :=
    (actual_bit (x:=T (M k x)%2^k) (t:=k-1) (k:=k) 0 (by omega) rfl).symm.trans
      (actual_bit 0 (by omega) (by rw [show k-1+1=k by omega,Nat.mod_mod]))
  rw [t,w]
  rw [W,U,← advance,← advance,show k-3+3=k-1+1 by omega,bit]
  exact ⟨rfl,rfl⟩

theorem different (hk : 5≤k) (ev : k%2=0) (c : candidate k x)
    (s : survives k x=true) (w : k/2 < ones x k - x%2) :
    bit (A k x) 3 ≠ bit (B k x) 3 := by
  obtain ⟨a,b,_⟩ := form hk ev c s w
  obtain ⟨p,q⟩ := arms hk ev s
  have o : D k x%2=1 := by
    unfold D
    induction mass k x with
    | zero => decide
    | succ i ih => rw [Nat.pow_succ]; omega
  have g : T (U k x) = 1+2*D k x := by rw [T,rule,if_pos (by omega)]; omega
  have h : T (T (U k x)) = 2+3*D k x := by rw [odd_rule (by omega)]; omega
  rw [p,q]
  change T (T (T (U k x)))%2 ≠ T (W k x)%2
  rw [h,odd_rule (x:=2+3*D k x) (by omega),odd_rule (x:=W k x) (by omega)]
  omega

theorem drop (hk : 5≤k) (c : candidate k x) (s : survives k x=true)
    (ca : candidate k (A k x)) (cb : candidate k (B k x)) :
    ones x k - x%2 ≤ k/2 ∨
    ones (A k x) k - A k x%2 ≤ k/2 ∨
    ones (B k x) k - B k x%2 ≤ k/2 := by
  rcases Nat.mod_two_eq_zero_or_one k with e|e
  · by_cases w : k/2 < ones x k - x%2
    · by_cases p : k/2 < ones (A k x) k - A k x%2
      · by_cases q : k/2 < ones (B k x) k - B k x%2
        · exact False.elim (different hk e c s w
            ((dense hk e ca p).1.trans (dense hk e cb q).1.symm))
        · omega
      · omega
    · omega
  · exact .inl (odd hk e c s)

theorem attained (hk : 5≤k) {S : Nat → Prop} (c : Closed k S) (sx : S x) :
    ∃ y, S y ∧ ones y k - y%2 ≤ k/2 := by
  obtain ⟨cx,s,a,b⟩ := c x sx
  rcases drop hk cx s (c _ a).1 (c _ b).1 with u|u|u
  · exact ⟨x,sx,u⟩
  · exact ⟨_,a,u⟩
  · exact ⟨_,b,u⟩

theorem ceiling (hk : 5≤k) (c : candidate k x) (s : survives k x=true) :
    ones x k - x%2 ≤ k/2+1 := by
  rcases Nat.mod_two_eq_zero_or_one k with e|e
  · by_cases w : k/2 < ones x k - x%2
    · have g := (dense hk e c w).2.1
      have := actual hk c
      omega
    · omega
  · have := odd hk e c s
    omega

/-- At a width supporting a maximal parent, a passing child with a zero
at tick 3 must also have a second missing odd tick. -/
theorem second (hk : 5≤k) (ev : k%2=0) (c : candidate k x)
    (s : survives k x=true) (width : 4^((k-4)/2)%9=1) (zero : bit x 3=0) :
    ones x k - x%2 < k/2 := by
  let n := (k-4)/2
  have e : k-3=2*n+1 := by unfold n; omega
  have p (i : Nat) (hi : i<n) : bit (T (base k x)) (2*i)=0 := by
    have u := read_low hk x (2*i+3) (by omega)
    have z := blank hk c (i+2) (by omega) (by omega)
    rw [bit,bit,bit,show 2*i+3+1=2*(i+2)+k%2 by omega,z] at u
    exact u
  have m : base k x%2=0 := (read_low hk x 2 (by omega)).trans zero
  have a := actual hk c
  rw [mass,e,ones,m] at a
  have u := (SmallMachineReturnFork.profile hk c).2.2
  have g : base k x=2*T (base k x) := by rw [T,rule,if_pos m]; omega
  apply Nat.lt_of_not_ge
  intro w
  change ones x k=x%2+2+(0+ones (T (base k x)) (2*n)) at a
  have d : 2^(k-3)=2*4^n := by rw [e,Nat.pow_succ',Nat.pow_mul]
  have z : low k x < 8*4^n := by
    have q : 2^(k-1)=8*4^n := by rw [show k-1=2+(k-3) by omega,Nat.pow_add,d]; omega
    rw [← q,low]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  obtain ⟨lo,hi⟩ := alt n (T (base k x)) (by omega) p
  obtain ⟨j,f,h⟩ := hi (by omega)
  have small : j<9 := Nat.lt_of_mul_lt_mul_left (a:=4^n) (by omega)
  have t : 4^n*j%9=11%9 := Nat.mod_eq_mod_iff.mpr ⟨low k x,4^n*j,by omega⟩
  change 4^n%9=1 at width
  rw [Nat.mul_mod,width,Nat.one_mul,Nat.mod_mod,Nat.mod_eq_of_lt small] at t
  change j=2 at t
  rw [t] at f h
  have y := (common_bits hk c s).1
  change V k x%2=0 at y
  have o : 3^n%2=1 := by rw [Nat.pow_mod]; simp
  have v : H k x=2+3^n*2 := by rw [H,e,finish]; exact h
  have l : D k x=3^n := by
    have l : mass k x=n := by
      rw [mass,e,ones,m,Nat.zero_add]
      change ones (T (base k x)) (2*n)=n
      omega
    rw [D,l]
  rcases endpoints hk c s with ⟨_,b,_⟩|⟨b,_⟩
  · omega
  · rw [d] at b
    have : 0<4^n := Nat.pow_pos (by decide)
    omega

theorem compensate (hk : 5≤k) {S : Nat → Prop} (cl : Closed k S) (sx : S x)
    (w : k/2 < ones x k - x%2) :
    ones (A k x) k - A k x%2 < k/2 ∨ ones (B k x) k - B k x%2 < k/2 := by
  obtain ⟨c,s,a,b⟩ := cl _ sx
  rcases Nat.mod_two_eq_zero_or_one k with e|e
  · have h := (form hk e c s w).2.2
    have u := different hk e c s w
    have v := (last (A k x) 3).2.2
    have z := (last (B k x) 3).2.2
    rcases (show bit (A k x) 3=0 ∨ bit (B k x) 3=0 by omega) with f|f
    · exact .inl (second hk e (cl _ a).1 (cl _ a).2.1 h f)
    · exact .inr (second hk e (cl _ b).1 (cl _ b).2.1 h f)
  · have := odd hk e c s
    omega

end SmallMachineTop
