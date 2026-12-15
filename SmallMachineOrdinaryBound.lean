import SmallMachineAffineCycle

/-!
# A common invariant interval for the ordinary affine parts

The parity branches are fixed by the actual controlled walk. Keeping
those branches and deleting controls and wraps leaves an affine map
of a real variable. At each encounter [0,3] maps into (0,3), uniformly
in the choice of A or B for widths at least 32.
-/
namespace SmallMachineOrdinaryBound
open SmallMachineSingle SmallMachineProgram SmallMachineDelayed
open SmallMachineReturnWord SmallMachineOddBudget SmallMachineAffineCycle
open SmallMachineFiveArithmetic

variable {k x n : Nat} {S : Nat → Prop} {w : List Bool}

private theorem oddT (h : x%2=1) : rule false x=(3*x+1)/2 :=
  SmallMachineReturnFork.odd_rule h
theorem residue (c : candidate k x) : x%8=6 ∨ x%8=7 := by
  have a : rule false x%2=1 := c.2.2.1
  have b : rule false (rule false x)%2=1 := c.2.2.2
  rw [oddT a] at b
  rcases Nat.mod_two_eq_zero_or_one x with e|e
  · rw [rule,if_pos e] at a b; omega
  · rw [oddT e] at a b; omega

private theorem tickEq (x : Nat) :
    2*rule false x=3^(x%2)*x+x%2 := by
  rcases Nat.mod_two_eq_zero_or_one x with e|e
  · rw [rule,if_pos e,e,Nat.pow_zero,Nat.one_mul]; omega
  · rw [oddT e,e,Nat.pow_one]; omega

/-- A coarse initial bound that is used only for the first four ticks. -/
private theorem early (x n : Nat) :
    3^ones x n*x ≤ 2^n*finish x n ∧
    2^n*finish x n ≤ 3^ones x n*(x+2^n-1) := by
  induction n with
  | zero => simp [ones,finish]
  | succ n ih =>
    let y := finish x n
    have mul : 0<3^(ones x n) := Nat.pow_pos (by decide)
    have lo := ih.1
    have hi := ih.2
    have e := congrArg (2^n * ·) (tickEq y)
    dsimp only [y] at e
    rw [Nat.mul_left_comm _ 2,Nat.mul_add,Nat.mul_left_comm _ (3^_)] at e
    rw [(last _ _).1,(last _ _).2.1,Nat.pow_succ',Nat.mul_assoc,Nat.pow_add,Nat.mul_comm (3^ones x n)]
    have h : 2^n ≤ 3^ones x n*2^n := by
      simpa using Nat.mul_le_mul_right (2^n) mul
    rw [show x+2*2^n-1=(x+2^n-1)+2^n by have : 0<2^n := Nat.pow_pos (by decide); omega,
        Nat.mul_assoc,Nat.mul_assoc,Nat.mul_add (3^ones x n)]
    have pow : 0<2^n := Nat.pow_pos (by decide)
    rcases Nat.mod_two_eq_zero_or_one (finish x n) with p|p <;>
      rw [p] at e ⊢ <;> simp only [Nat.pow_zero,Nat.pow_one,Nat.mul_zero,Nat.mul_one] at e ⊢ <;> omega

private theorem pairCap (t : Nat) (z : bit t 0=0 ∨ bit t 1=0) :
    let m := 3^(t%2+rule false t%2)
    4*rule false (rule false t) + 2*m ≤ m*t+8 := by
  have a := tickEq t
  have b := tickEq (rule false t)
  change t%2=0 ∨ rule false t%2=0 at z
  dsimp only
  rcases Nat.mod_two_eq_zero_or_one t with p|p <;>
    rcases Nat.mod_two_eq_zero_or_one (rule false t) with q|q <;>
    rw [p,q] <;> rw [p] at a <;> rw [q] at b <;>
    simp only [Nat.pow_one,Nat.pow_zero,Nat.zero_add,Nat.add_zero] at * <;> omega

private theorem suffix (n t : Nat)
    (h : ∀ i<n, bit t (2*i)=0 ∨ bit t (2*i+1)=0) :
    2^(2*n)*finish t (2*n) + 2*3^ones t (2*n) ≤ 3^ones t (2*n)*t+2*2^(2*n) := by
  induction n generalizing t with
  | zero => simp [finish,ones]
  | succ n ih =>
    let y := rule false (rule false t)
    have tail (i : Nat) (b : i<n) : bit y (2*i)=0 ∨ bit y (2*i+1)=0 := by
      have u := h (i+1) (by omega)
      rw [show 2*(i+1)=2*i+1+1 by omega] at u
      exact u
    have g := ih y tail
    have b := pairCap t (h 0 (by omega))
    have s := Nat.mul_le_mul_left (3^ones y (2*n)) b
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm _ 4,Nat.mul_left_comm _ 2] at s
    rw [show 2*(n+1)=2*n+1+1 by omega,finish,finish,ones,ones,← Nat.add_assoc,
        Nat.pow_add 3,Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc 2,Nat.mul_assoc 2,
        Nat.mul_comm (3^(_+_)),Nat.mul_assoc (3^ones _ _)]
    unfold y at *
    omega

private theorem even (hk : 5≤k) (c : candidate k x)
    (lo : 2≤n) (hi : 2*n≤k) :
    2^(2*n)*finish x (2*n) ≤ 3^ones x (2*n)*(x+15) + 2*2^(2*n) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
  let t := finish x 4
  have h (i : Nat) (l : i<j) : bit t (2*i)=0 ∨ bit t (2*i+1)=0 := by
    have v := SmallMachineTop.blank hk c (i+2) (by omega) (by omega)
    rcases Nat.mod_two_eq_zero_or_one k with e|e
    · rw [show 2*(i+2)+k%2=2*i+1+1+1+1 by omega] at v
      exact .inl v
    · rw [show 2*(i+2)+k%2=2*i+1+1+1+1+1 by omega] at v
      exact .inr v
  have a : 16*t ≤ 3^ones x 4*(x+15) := by
    have r := (early x 4).2
    rw [show x+2^4-1=x+15 by omega] at r
    exact r
  have b := Nat.mul_le_mul_left (3^ones t (2*j)) a
  rw [Nat.mul_left_comm _ 16,← Nat.mul_assoc (3^ones t _) (3^ones x _),← Nat.pow_add,Nat.add_comm (ones t _)] at b
  have f : finish x (2*(2+j))=finish t (2*j) := by
    rw [show 2*(2+j)=2*j+1+1+1+1 by omega]; rfl
  have g : ones x (2*(2+j))=ones x 4+ones t (2*j) := by
    rw [show 2*(2+j)=2*j+1+1+1+1 by omega]
    simp only [t,ones,finish,Nat.add_assoc,Nat.zero_add]
  have r := suffix j t h
  rw [f,g,show 2*(2+j)=4+2*j by omega,Nat.pow_add 2,Nat.mul_assoc]
  omega

private theorem unwrapped (hk : 5≤k) (c : candidate k x)
    (lo : 4≤n) (hi : n≤k+1) (ev : n%2=0) :
    2^(min n k)*finish x (min n k) ≤
      3^ones x (min n k)*(x+15)+2*2^n := by
  by_cases short : n≤k
  · rw [Nat.min_eq_left short]
    have h := even hk c (n:=n/2) (by omega) (by omega)
    rwa [show 2*(n/2)=n by omega] at h
  · rw [Nat.min_eq_right (by omega)]
    let j := k/2
    have a := even hk c (n:=j) (by unfold j; omega) (by unfold j; omega)
    let y := finish x (2*j)
    have b := congrArg (2^(2*j)*·) (tickEq y)
    dsimp only [y] at b
    rw [Nat.mul_left_comm _ 2,Nat.mul_add,Nat.mul_left_comm _ (3^_)] at b
    rw [show n=2*j+1+1 by unfold j; omega,show k=2*j+1 by unfold j; omega,
        (last _ _).1,(last _ _).2.1,Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,
        Nat.pow_add 3,Nat.mul_comm (3^ones x _),Nat.mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one (finish x (2*j)) with u|u <;>
      rw [u] at b ⊢ <;> simp only [Nat.pow_zero,Nat.pow_one,Nat.mul_zero,Nat.mul_one] at b ⊢ <;> omega

theorem cost (hk : 5≤k) (c : candidate k x) (b : Bool) :
    paid k x b=ones x (min (length k b) k) := by
  by_cases h : length k b≤k
  · rw [Nat.min_eq_left h]
    exact exactCharge hk h _ _
  · rw [Nat.min_eq_right (by omega)]
    cases b
    · exact SmallMachineOddBudget.ordinary hk c
    · simp [length,L] at h; omega

/-- Every complete return between passing encounters has at most one odd tick
more than the number of pairs. This holds separately for both arms. -/
theorem excess (hk : 5≤k) (c : candidate k x) (h : survives k x=true)
    (b : Bool) (child : candidate k (move k b x)) :
    2*paid k x b ≤ length k b+2 := by
  have m := SmallMachineTop.ceiling hk c h
  rcases Nat.mod_two_eq_zero_or_one k with e|e
  · have u := (SmallMachineOddBudget.free hk c).2 e
    cases b
    · rw [SmallMachineOddBudget.ordinary hk c]
      simp [length,L]; omega
    · have := shorter hk child
      simp [length,L]; omega
  · have v := SmallMachineTop.odd hk e c h
    cases b
    · rw [SmallMachineOddBudget.ordinary hk c]
      simp [length,L]; omega
    · have := shorter hk child
      simp [length,L]; omega

private theorem slope (n : Nat) (h : 15≤n) : 18*3^(n+1)<4^n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => decide
  | succ d ih =>
    have u := ih (by omega)
    change 18*3^((15+d+1)+1)<4^((15+d)+1)
    rw [Nat.pow_succ',Nat.pow_succ' (n:=15+d) (m:=4)]
    omega

theorem cap (hk : 32≤k) (c : candidate k x) (h : survives k x=true)
    (b : Bool) (child : candidate k (move k b x)) :
    0 ≤ (moveTerms k x b).ordinary ∧
    (moveTerms k x b).ordinary + 3*(3:Int)^paid k x b < 3*2^length k b := by
  have five : 5≤k := by omega
  let n := L k-b.toNat
  have lo : 15≤n := by unfold n L; cases b <;> simp <;> omega
  have hi : 2*n≤k+1 := by unfold n L; omega
  have l : paid k x b ≤ n+1 := by
    have e := excess five c h b child
    change 2*_≤2*n+2 at e
    omega
  have h : 18*3^paid k x b < 2^length k b := by
    have a := Nat.pow_le_pow_right (by decide : 0<3) l
    have t := slope n lo
    change _<2^(2*n)
    rw [Nat.pow_mul,show (2:Nat)^2=4 by decide]
    omega
  have f := early x (min (length k b) k)
  have g := unwrapped five c (n:=length k b) (by change 4≤2*n; omega) hi (by unfold length; omega)
  rw [← cost five c b] at f g
  rw [Nat.mul_add] at g
  have m := Int.ofNat_le.mpr f.1
  have u := Int.ofNat_le.mpr g
  have t := Int.ofNat_lt.mpr h
  simp only [Int.natCast_mul,Int.natCast_pow,Int.natCast_add,Int.cast_ofNat_Int] at m u t
  have e := SmallMachineAffineCycle.ordinary five c b
  omega

private theorem extend {a b c d u v : Int} (p : 0 < b) (q : 0 < c)
    (l : 0≤u ∧ u+3*a<3*b) (r : 0≤v ∧ v+3*c≤3*d) :
    0≤c*u+b*v ∧ (c*u+b*v)+3*(a*c)<3*(b*d) := by
  have s := Int.mul_lt_mul_of_pos_left l.2 q
  have t := Int.mul_le_mul_of_nonneg_left r.2 (Int.le_of_lt p)
  have n := Int.mul_nonneg (Int.le_of_lt q) l.1
  have m := Int.mul_nonneg (Int.le_of_lt p) r.1
  grind

/-- Stronger than bounding one chosen cycle. Every nonempty word
that passes all tests, including the last one, has a contracting
ordinary affine part with fixed point strictly below three. -/
theorem interval (hk : 32≤k) (l : Small k x) (safe : passes k w x=true)
    (pos : 0<w.length) :
    0≤(terms k w x).ordinary ∧
    (terms k w x).ordinary + 3*(3:Int)^spent k w x < 3*2^elapsed k w := by
  induction w generalizing x with
  | nil => simp at pos
  | cons b w ih =>
    rw [passes,Bool.and_eq_true] at safe
    have five : 5≤k := by omega
    have ly := step five l safe.1 b
    have sy : survives k (move k b x)=true := by
      cases w <;> simp [passes] at safe <;> grind
    have f := cap hk (alive five l safe.1) safe.1 b (alive five ly sy)
    have r : 0≤(terms k w (move k b x)).ordinary ∧
        (terms k w (move k b x)).ordinary + 3*(3:Int)^spent k w (move k b x) ≤ 3*2^elapsed k w := by
      by_cases e : w=[]
      · subst w; simp [terms,zero,spent,elapsed]
      obtain ⟨a,h⟩ := ih ly safe.2 (by simp [List.length_pos_iff,e])
      exact ⟨a,Int.le_of_lt h⟩
    rw [spent,elapsed,Int.pow_add,Int.pow_add]
    exact extend (Int.pow_pos (by decide)) (Int.pow_pos (by decide)) f r

/-- At a return the control contribution, divided by the cycle
denominator, locates the start within three units. -/
theorem compensation (hk : 32≤k) (l : Small k x) (safe : passes k w x=true)
    (pos : 0<w.length) (closed : target k w x=x) :
    let d := (2:Int)^elapsed k w - 3^spent k w x
    let a := (2:Int)^k*(terms k w x).control
    0<d ∧ d*(x-3:Int)<a ∧ a≤d*x ∧ 0<(terms k w x).control := by
  obtain ⟨lo,hi⟩ := interval hk l safe pos
  have e := SmallMachineAffineCycle.cycle (by omega : 5≤k) closed
  have z : survives k x=true := by
    cases w <;> simp [passes] at safe <;> grind
  have r := residue (alive (by omega) l z)
  have p : 0<(2:Int)^elapsed k w - 3^spent k w x := by omega
  have u := Int.mul_nonneg (Int.le_of_lt p) (by omega : 0≤(x:Int)-3)
  dsimp only
  refine ⟨p,?_,by omega,?_⟩
  · rw [Int.mul_sub]; omega
  · rw [Int.mul_sub] at u
    exact cyclePositive (by omega) closed (by omega)

private theorem six (r : Nat) (h : 26≤r) :
    2*4^(r+1) * 3^((r+1)*6) < 4^(r*6) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => decide +kernel
  | succ d ih =>
    change 2*4^(26+d+1+1) * 3^((26+d+1+1)*6) < 4^((26+d+1)*6)
    conv => rhs; rw [Nat.add_mul,Nat.one_mul,Nat.pow_add]
    rw [Nat.pow_succ',Nat.add_mul (26+d+1) 1,Nat.one_mul,Nat.pow_add 3,
        Nat.mul_left_comm 2 4,← Nat.mul_assoc,Nat.mul_assoc 4]
    omega

private theorem longPower (r n : Nat) (h : 26≤r) (p : 6≤n) :
    2*4^(r+1) * 3^((r+1)*n) < 4^(r*n) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le p
  clear p
  induction d with
  | zero => exact six r h
  | succ d ih =>
    change 2*4^(r+1) * 3^((r+1)*(6+d+1)) < 4^(r*(6+d+1))
    rw [Nat.mul_succ,Nat.mul_succ,Nat.pow_add 3,Nat.pow_add 4 (r*(6+d)),← Nat.mul_assoc]
    have t := slope r (by omega)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih (Nat.pow_pos (by decide)))
      (Nat.mul_le_mul_left _ (by omega))

private theorem counts (hk : 54≤k) (l : Small k x) (safe : passes k w x=true) :
    (k/2-1)*w.length ≤ elapsed k w/2 ∧ spent k w x ≤ elapsed k w/2+w.length := by
  induction w generalizing x with
  | nil => simp [elapsed,spent]
  | cons b w ih =>
    rw [passes,Bool.and_eq_true] at safe
    have five : 5≤k := by omega
    have ly := step five l safe.1 b
    have sy : survives k (move k b x)=true := by
      cases w <;> simp [passes] at safe <;> grind
    have g := excess five (alive five l safe.1) safe.1 b (alive five ly sy)
    have r := ih ly safe.2
    rw [elapsed,spent,List.length_cons,Nat.mul_succ]
    unfold length L at *
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] at * <;> omega

/-- Six moves suffice to make the starting value's contribution
less than one unit, even when all the choices are adversarial. -/
theorem sixSlope (hk : 54≤k) (l : Small k x) (safe : passes k w x=true)
    (p : 6≤w.length) : 3^spent k w x * 2^k < 2^elapsed k w := by
  let r := k/2-1
  have h : 26≤r := by unfold r; omega
  obtain ⟨u,v⟩ := counts hk l safe
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le u
  have b : 2^k ≤ 2*4^(r+1) := by
    rw [← show 2^(2*(r+1))=4^(r+1) from Nat.pow_mul 2 2 (r+1),← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by unfold r; omega)
  have a := Nat.pow_le_pow_right (by decide : 0<3) v
  have e : elapsed k w/2=r*w.length+j := eq
  rw [e,show r*w.length+j+w.length=(r+1)*w.length+j by rw [Nat.add_mul,Nat.one_mul]; omega,
      Nat.pow_add] at a
  have t := Nat.mul_lt_mul_of_pos_right (longPower r w.length h p)
    (Nat.pow_pos (by decide : 0<3) (n:=j))
  rw [Nat.mul_assoc] at t
  rw [Nat.mul_comm]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul b a)
  apply Nat.lt_of_lt_of_le t
  apply Nat.le_trans (Nat.mul_le_mul_left (4^(r*w.length)) (Nat.pow_le_pow_left (by decide : 3≤4) j))
  rw [← Nat.pow_add,← e,← show 2^(2*(elapsed k w/2))=4^(elapsed k w/2) from Nat.pow_mul 2 2 _]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The aggregate contribution of the wires and wraps determines
the endpoint to within four units. This applies to finite words,
without assuming a return, an infinite path or a closed set. -/
theorem sixMoves (hk : 54≤k) (l : Small k x) (safe : passes k w x=true)
    (p : 6≤w.length) :
    let y := target k w x
    let d := (2:Int)^elapsed k w
    let a := (2:Int)^k*(terms k w x).control
    d*((y:Int)-4)<a ∧ a≤d*y ∧ 0<(terms k w x).control := by
  have f : 5≤k := by omega
  have e := walk f w x
  unfold Exact at e
  have s := sixSlope hk l safe p
  have v := Int.ofNat_lt.mpr
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left l.1 (Nat.pow_pos (by decide))) s)
  simp only [Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int] at v
  have b := interval (by omega) l safe (by omega)
  have pos := Int.pow_pos (by decide : (0:Int)<3) (m:=spent k w x)
  have nonneg := Int.mul_nonneg (Int.le_of_lt pos) (Int.natCast_nonneg x)
  have sy := remains f l safe
  have lastTest : survives k (target k w x)=true := by
    have a := SmallMachineReturnWord.append k x w []
    simp only [List.append_nil,passes.eq_1,safe,Bool.true_and] at a
    exact a.symm
  have u := residue (alive f sy lastTest)
  have h := Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by decide : (0:Int)<2) (m:=elapsed k w)))
    (show 0≤(target k w x:Int)-4 by omega)
  dsimp only
  rw [Int.mul_sub] at h ⊢
  refine ⟨by omega,by omega,?_⟩
  exact Int.pos_of_mul_pos_right (by omega : 0<(2:Int)^k*(terms k w x).control)
    (Int.pow_pos (by decide))

/-- Dividing the signed contribution by eight times the scale
recovers all endpoint bits above the bottom three. -/
private theorem quotient {a d : Int} {y : Nat} (p : 0<d)
    (u : y%8=6 ∨ y%8=7) (lo : d*((y:Int)-4)<a) (hi : a≤d*y) :
    a/(8*d)=(y/8:Nat) := by
  have l := Int.mul_le_mul_of_nonneg_left
    (show (8:Int)*(y/8:Nat)≤(y:Int)-4 by omega) (Int.le_of_lt p)
  have h := Int.mul_lt_mul_of_pos_left (show (y:Int)<8*((y/8:Nat)+1:Int) by omega) p
  rw [Int.mul_left_comm] at l h
  rw [← Int.mul_assoc] at l h
  have t : 0<8*d := by omega
  apply Int.le_antisymm
  · have g := (Int.ediv_lt_iff_lt_mul t).mpr
      (show a<((y/8:Nat)+1:Int)*(8*d) by rw [Int.mul_comm]; omega)
    omega
  · apply (Int.le_ediv_iff_mul_le t).mpr
    rw [Int.mul_comm]
    omega

theorem recover (hk : 54≤k) (l : Small k x) (safe : passes k w x=true)
    (p : 6≤w.length) :
    ((2:Int)^k*(terms k w x).control)/(8*2^elapsed k w) = (target k w x/8:Nat) := by
  have f : 5≤k := by omega
  have a := SmallMachineReturnWord.append k x w []
  simp only [List.append_nil,passes.eq_1,safe,Bool.true_and] at a
  have r := residue (alive f (remains f l safe) a.symm)
  obtain ⟨u,v,_⟩ := sixMoves hk l safe p
  exact quotient (Int.pow_pos (by decide)) r u v


theorem recoverEven (hk : 54≤k) (ev : k%2=0) (l : Small k x)
    (safe : passes k w x=true) (p : 6≤w.length) :
    (target k w x:Int)=8*(((2:Int)^k*(terms k w x).control)/(8*2^elapsed k w))+6 := by
  have f : 5≤k := by omega
  have a := SmallMachineReturnWord.append k x w []
  simp only [List.append_nil,passes.eq_1,safe,Bool.true_and] at a
  have c := alive f (remains f l safe) a.symm
  have r := residue c
  have e := (SmallMachineOddBudget.free f c).2 ev
  rw [recover hk l safe p]
  omega

/-- Universal closure forces positive aggregate compensation along
*every* branch by six moves, even when the start need not recur. -/
theorem allWords (hk : 54≤k) (trap : Avoids k x) (w : List Bool) (p : 6≤w.length) :
    0<(terms k w x).control :=
  (sixMoves hk trap.1 (trap.2 w) p).2.2
end SmallMachineOrdinaryBound
