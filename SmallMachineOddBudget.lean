import SmallMachineTop

/-!
# Actual odd inputs along a chosen sequence of both returns

At a passing encounter x count s(x) on ordinary ticks 1 through k−1.
The actual moves have different lengths. A boundary correction by
twice the initial parity lets us sum a common inequality along a path.
-/
namespace SmallMachineOddBudget
open SmallMachineSingle SmallMachineProgram SmallMachineSpacing SmallMachineThin
open SmallMachinePairCarry SmallMachineReserve SmallMachineDelayed SmallMachineReturnWord

variable {k x a n m : Nat} {S : Nat → Prop}

def score (k x : Nat) := ones x k - x%2
def length (k : Nat) (b : Bool) := 2*(L k-b.toNat)

/-- Count both actual inputs to each pair, starting with the given wire
and taking the ordinary policy for every later pair. -/
def charge (k : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | n+1,x,a =>
    let y := pair (2^k) x a
    x%2 + nextLow (2^k) x a%2 + charge k n y (wire k y)

def paid (k x : Nat) (b : Bool) :=
  charge k (L k-b.toNat) x (if b then 1-wire k x else wire k x)

private theorem two (hk : 5≤k) (room : 2+n≤k) (x a : Nat) :
    ones x (2+n)=x%2+nextLow (2^k) x a%2+ones (pair (2^k) x a) n := by
  induction n with
  | zero => rw [pair_parity (by omega),ones,ones,ones,ones,bit,bit]; omega
  | succ n ih =>
    rw [Nat.add_succ,(last _ _).2.1,(last (pair _ _ _) _).2.1,
        ← (last _ _).2.2,← (last (pair _ _ _) _).2.2,
        shift_bit (by omega) _ _ _ (by omega),if_neg (by omega),ih (by omega)]
    omega

theorem exactCharge (hk : 5≤k) (room : 2*n≤k) (x a : Nat) :
    charge k n x a = ones x (2*n) := by
  induction n generalizing x a with
  | zero => rfl
  | succ n ih =>
    rw [charge,show 2*(n+1)=2+2*n by omega,two hk (by omega) x a]
    simp only [ih (by omega)]

private theorem free (hk : 5≤k) (c : candidate k x) :
    delta (2^k) x=false ∧ (k%2=0 → x%2=0) := by
  have h := c.2.1
  have g := forced_le k x
  have t (p j : Nat) (b : 2≤j) : bit x p+bit x (2+p)≤count x p j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : j=1
      · subst j; simp [count]
      · rw [count]; have := ih (by omega); omega
  have u := t (k%2) (k/2) (by omega)
  unfold size at h
  have v := c.2.2
  have a : forced k x=0 ∧ (k%2=0 → x%2=0) := by
    rcases Nat.mod_two_eq_zero_or_one k with e|e <;> rw [e] at u h
    · simp only [Nat.add_zero,bit.eq_1] at u
      omega
    · omega
  exact ⟨by simpa [forced] using a.1,a.2⟩

theorem ordinary (hk : 5≤k) (c : candidate k x) : paid k x false=ones x k := by
  change charge k (L k) x (wire k x) = _
  rcases Nat.mod_two_eq_zero_or_one k with e|e
  · rw [exactCharge hk (by unfold L; omega),show 2*L k=k by unfold L; omega]
  · have u : bit (play k x) (k-2)=0 := by
      rw [play,inserted hk,delay_formula _ _ _ (lawful _ _).1,free_wire (free hk c).1,if_pos rfl]
    rw [show L k=k/2+1 by unfold L; omega,charge]
    change _ + charge k (k/2) (play k x) _=_
    rw [exactCharge hk (by omega),show 2*(k/2)=k-2+1 by omega,(last _ _).2.1,
        ← (last _ _).2.2,u,Nat.add_zero]
    exact (two hk (n:=k-2) (by omega) x (wire k x) |>.symm.trans
      (congrArg (ones x) (by omega)))

private theorem back (hk : 5≤k) (x i : Nat) (room : length k true+i<k) :
    bit (B k x) i=bit x (length k true+i) := by
  change 2*(L k-1)+i<k at room
  have h : 2≤L k := by unfold L; omega
  rw [B,SmallMachineSingle.transport hk _ _ _ (by omega),change,
      shift_bit (by omega) _ _ _ (by omega),if_neg (by omega)]
  congr 1; change _=2*(L k-1)+i; omega

theorem shorter (hk : 5≤k) (c : candidate k (B k x)) :
    paid k x true+B k x%2+(1-k%2)=ones x k := by
  have f : length k true+2=k+k%2 := by simp [length,L]; omega
  have h : paid k x true=ones x (length k true) :=
    exactCharge hk (n:=L k-1) (by unfold L; omega) _ _
  have b := back hk x 0 (by omega)
  rw [bit.eq_1,Nat.add_zero] at b
  rw [h,b]
  rcases Nat.mod_two_eq_zero_or_one k with e|e
  · have a := (back hk x 1 (by omega)).symm.trans c.2.2.1
    have r : ones x k=ones x (length k true+1+1) := congrArg _ (by omega)
    rw [r,(last _ _).2.1,← (last _ _).2.2,a,(last _ _).2.1,← (last _ _).2.2,e]
  · have r : ones x k=ones x (length k true+1) := congrArg _ (by omega)
    rw [r,(last _ _).2.1,← (last _ _).2.2,e,Nat.sub_self,Nat.add_zero]

theorem account (hk : 5≤k) (cl : Closed k S) (sx : S x) (b : Bool) :
    2*paid k x b + 2*(move k b x%2) + 2*(k/2) ≤
      length k b + 2*(x%2) + 2*score k x := by
  obtain ⟨c,s,sa,sb⟩ := cl _ sx
  unfold score
  cases b
  · rw [ordinary hk c]
    have t := (free hk (cl _ sa).1).2
    simp [length,L,move]
    omega
  · have t := shorter hk (cl _ sb).1
    simp only [length,L,move,Bool.toNat_true,if_true]
    omega

/-- The child with the lower score is unnecessary. It suffices to take
A whenever A meets the threshold and to take B otherwise. -/
def pick (k m x : Nat) := decide (m < score k (A k x))
def next (k m x : Nat) := move k (pick k m x) x

def ForkBound (k m : Nat) (S : Nat → Prop) :=
  ∀ x, S x → score k x ≤ m ∨ score k (A k x) ≤ m ∨ score k (B k x) ≤ m

theorem universal (hk : 5≤k) (cl : Closed k S) : ForkBound k (k/2) S := by
  intro x sx
  obtain ⟨c,s,sa,sb⟩ := cl x sx
  exact SmallMachineTop.drop hk c s (cl _ sa).1 (cl _ sb).1

private theorem stays (cl : Closed k S) (sx : S x) : S (next k m x) := by
  obtain ⟨_,_,sa,sb⟩ := cl _ sx
  unfold next move
  split <;> assumption

theorem budget (hk : 5≤k) (cl : Closed k S) (h : ForkBound k m S) (sx : S x) :
    score k x + score k (next k m x) ≤ k/2+1+m := by
  have p (y : Nat) (sy : S y) : score k y≤k/2+1 :=
    SmallMachineTop.ceiling hk (cl _ sy).1 (cl _ sy).2.1
  have u := p x sx
  have v := p _ (stays (m:=m) cl sx)
  have e := h x sx
  by_cases t : m < score k (A k x)
  · rw [show next k m x=B k x by simp [next,move,pick,t]] at v ⊢
    omega
  · rw [show next k m x=A k x by simp [next,move,pick,t]]
    omega

def word (k m : Nat) : Nat → Nat → List Bool
  | 0,_ => []
  | n+1,x =>
    let y := next k m x
    pick k m x :: pick k m y :: word k m n (next k m y)

def elapsed (k : Nat) : List Bool → Nat
  | [] => 0
  | b::w => length k b + elapsed k w

def spent (k : Nat) : List Bool → Nat → Nat
  | [],_ => 0
  | b::w,x => paid k x b + spent k w (move k b x)

theorem sizeWord (k m n x : Nat) : (word k m n x).length=2*n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [word,ih]; omega

/-- The two endpoint terms cancel on a closed walk. Taking m = k/2
works unconditionally in every closed set. Smaller thresholds yield
a strict saving when m + 1 < k/2. -/
theorem upper (hk : 5≤k) (cl : Closed k S) (h : ForkBound k m S) (sx : S x)
    (n : Nat) :
    let w := word k m n x
    2*spent k w x + 2*(target k w x%2) + 2*n*(k/2) ≤
      elapsed k w + 2*(x%2) + 2*n*(m+1) := by
  induction n generalizing x with
  | zero => simp [word,spent,target,elapsed]
  | succ n ih =>
    let y := next k m x
    let z := next k m y
    have sy : S y := stays cl sx
    have sz : S z := stays cl sy
    have t := ih sz
    have p := account hk cl sx (pick k m x)
    have q := account hk cl sy (pick k m y)
    have r := budget hk cl h sx
    simp only [word,spent,target,elapsed,Nat.mul_succ 2 n,Nat.add_mul]
    dsimp only [y,z,next] at p q t r ⊢
    omega

private theorem repeats (f : Nat → Nat) (b : Nat) (bound : ∀ i, f i < b) :
    ∃ i j, i<j ∧ f i=f j := by
  induction b generalizing f with
  | zero => have := bound 0; omega
  | succ b ih =>
    by_cases hit : ∃ i, f i=b
    · obtain ⟨i,e⟩ := hit
      by_cases again : ∃ j, i<j ∧ f j=b
      · obtain ⟨j,l,h⟩ := again
        exact ⟨i,j,l,e.trans h.symm⟩
      have tail (j : Nat) : f (i+1+j)<b := by
        have t : f (i+1+j)≠b := fun h => again ⟨_,by omega,h⟩
        have := bound (i+1+j)
        omega
      obtain ⟨a,c,l,h⟩ := ih _ tail
      exact ⟨i+1+a,i+1+c,by omega,h⟩
    · exact ih f (fun i => by have := bound i; have : f i≠b := fun h => hit ⟨i,h⟩; omega)

private def iter (k m : Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => iter k m n (next k m (next k m x))

private theorem splitAt (k m i j x : Nat) :
    iter k m (i+j) x=target k (word k m j (iter k m i x)) (iter k m i x) := by
  induction i generalizing x with
  | zero =>
    simp only [Nat.zero_add,iter]
    induction j generalizing x with
    | zero => rfl
    | succ j ih =>
      rw [iter,ih]; rfl
  | succ i ih => rw [Nat.succ_add,iter,ih,iter]

private theorem loop (cl : Closed k S) (sx : S x) (m : Nat) :
    ∃ y n, S y ∧ 0<n ∧ target k (word k m n y) y=y := by
  have stable (i : Nat) : S (iter k m i x) := by
    induction i generalizing x with
    | zero => exact sx
    | succ i ih => exact ih (stays cl (stays cl sx))
  obtain ⟨i,j,l,e⟩ := repeats (fun i => iter k m i x) (2^k) (fun i => (cl _ (stable i)).1.1)
  let y := iter k m i x
  let w := word k m (j-i) y
  have t : target k w y=y := by
    rw [show target k w y=iter k m (i+(j-i)) x from (splitAt k m i (j-i) x).symm,
        show i+(j-i)=j by omega]
    exact e.symm
  exact ⟨y,j-i,stable i,by omega,t⟩

/-- Every nonempty closed set contains a repeatable, nonempty word
satisfying the actual odd-input budget. -/
theorem cycle (hk : 5≤k) (cl : Closed k S) (h : ForkBound k m S) (sx : S x) :
    ∃ y n w, S y ∧ 0<n ∧ w.length=2*n ∧ passes k w y=true ∧ target k w y=y ∧
      2*spent k w y+2*n*(k/2) ≤ elapsed k w+2*n*(m+1) := by
  obtain ⟨y,n,sy,pos,t⟩ := loop cl sx m
  refine ⟨y,n,word k m n y,sy,pos,sizeWord _ _ _ _,locked cl sy _,t,?_⟩
  have p := upper hk cl h sy n
  dsimp only at p
  rw [t] at p
  omega

/-- A decreasing score at each individual fork would be a much
stronger claim. It fails even when both children pass the next test. -/
theorem increase :
    let k := 54
    let x := 17314854067393198
    candidate k x ∧ survives k x=true ∧
    survives k (A k x)=true ∧ survives k (B k x)=true ∧
    score k x=20 ∧ score k (A k x)=21 ∧ score k (B k x)=21 := by
  simp only [candidate]
  decide +kernel

/-- One unit is available whenever the current score is at least r.
A maximal score consumes it and must lead to a score strictly below r. -/
def unit (k x : Nat) := if k/2 ≤ score k x then 1 else 0

theorem credit (hk : 5≤k) (cl : Closed k S) (sx : S x) :
    score k x + unit k (next k (k/2-1) x) ≤ k/2 + unit k x := by
  have bound : score k x ≤ k/2+1 := SmallMachineTop.ceiling hk (cl _ sx).1 (cl _ sx).2.1
  by_cases w : k/2 < score k x
  · have f : score k (A k x)<k/2 ∨ score k (B k x)<k/2 :=
      SmallMachineTop.compensate hk cl sx w
    have g : score k (next k (k/2-1) x)<k/2 := by
      by_cases t : k/2-1<score k (A k x)
      · simp [next,move,pick,t]; omega
      · simp [next,move,pick,t]; omega
    rw [unit,if_neg (by omega),unit,if_pos (by omega)]
    omega
  · unfold unit; split <;> split <;> omega

def potential (k x : Nat) := 2*(x%2) + 2*unit k x

theorem halfStep (hk : 5≤k) (cl : Closed k S) (sx : S x) :
    let b := pick k (k/2-1) x
    2*paid k x b + potential k (move k b x) ≤ length k b + potential k x := by
  have h := credit hk cl sx
  have a := account hk cl sx (pick k (k/2-1) x)
  unfold next at h
  dsimp only [potential]
  omega

theorem halfPath (hk : 5≤k) (cl : Closed k S) (sx : S x) (n : Nat) :
    let w := word k (k/2-1) n x
    2*spent k w x + potential k (target k w x) ≤ elapsed k w + potential k x := by
  induction n generalizing x with
  | zero => simp [word,spent,target,elapsed]
  | succ n ih =>
    have sy := stays (m:=k/2-1) cl sx
    have t := ih (stays (m:=k/2-1) cl sy)
    have p := halfStep hk cl sx
    have q := halfStep hk cl sy
    simp only [word,spent,target,elapsed]
    dsimp only [next] at p q t ⊢
    omega

/-- At every width, a trap contains a positive-length repeatable
word with at most half of its actual input ticks odd. -/
theorem half (hk : 5≤k) (cl : Closed k S) (sx : S x) :
    ∃ y w, S y ∧ 0<w.length ∧ passes k w y=true ∧ target k w y=y ∧
      2*spent k w y ≤ elapsed k w := by
  obtain ⟨y,n,sy,pos,t⟩ := loop cl sx (k/2-1)
  refine ⟨y,word k (k/2-1) n y,sy,by rw [sizeWord]; omega,locked cl sy _,t,?_⟩
  have p := halfPath hk cl sy n
  dsimp only at p
  rw [t] at p
  omega

/-- Direct formulation with the quantifier over all finite words.
The multiplier of the selected cycle is strictly less than one. -/
theorem fromAllWords (hk : 5≤k) (l : Small k x) (safe : ∀ v, passes k v x=true) :
    ∃ y w, Avoids k y ∧ 0<w.length ∧ target k w y=y ∧ 0<elapsed k w ∧
      2*spent k w y ≤ elapsed k w ∧ 3^spent k w y < 2^elapsed k w := by
  obtain ⟨y,w,h,t,_,r,b⟩ := half hk (closed_avoids hk) (x:=x) ⟨l,safe⟩
  have p : 0<elapsed k w := by
    cases w with
    | nil => simp at t
    | cons a w => cases a <;> simp [elapsed,length,L] <;> omega
  refine ⟨y,w,h,t,r,p,b,?_⟩
  by_cases zero : spent k w y=0
  · rw [zero,Nat.pow_zero]
    exact Nat.lt_of_lt_of_le (show 1<2^1 by decide) (Nat.pow_le_pow_right (by decide) p)
  · have f : 3^spent k w y < 4^spent k w y :=
      Nat.pow_lt_pow_left (by decide) zero
    have d := Nat.pow_le_pow_right (by decide : 0<2) b
    rw [Nat.pow_mul] at d
    exact Nat.lt_of_lt_of_le f d

open SmallMachineReturns

private theorem edges (lt : x<2^k) (a : Nat) (b : a<2)
    (g : a≠0 ∨ delta (2^k) x=false) (n : Nat) :
    Path (2^k) x (run k n (pair (2^k) x a)) ((charge k (n+1) x a : Int)-(n+1:Nat)) := by
  induction n generalizing x a with
  | zero =>
    simpa [charge,run,pair,weight] using Path.edge lt b g
  | succ n ih =>
    let y := pair (2^k) x a
    have tail := ih (x:=y) (pair_lt lt) _ (lawful k y).1 (lawful k y).2.1
    have p := Path.append (Path.edge lt b g) tail
    rw [run,charge]
    have cast {Q x y : Nat} {u v : Int} (p : Path Q x y u) (e : u=v) : Path Q x y v := e ▸ p
    refine cast p ?_
    dsimp only [weight,y]
    omega

theorem path (hk : 5≤k) (cl : Closed k S) (sx : S x) (w : List Bool) :
    ∃ u, Path (2^k) x (target k w x) u ∧
      2*u + (elapsed k w : Int) = 2*(spent k w x : Int) := by
  induction w generalizing x with
  | nil => exact ⟨0,.nil _,rfl⟩
  | cons b w ih =>
    obtain ⟨c,_,sa,sb⟩ := cl x sx
    have t : S (move k b x) := by cases b <;> assumption
    obtain ⟨v,p,h⟩ := ih t
    let u : Int := (paid k x b : Int) - ((L k-b.toNat:Nat):Int)
    have q : Path (2^k) x (move k b x) u := by
      dsimp only [u,paid,move]
      have l : 2≤L k := by unfold L; omega
      cases b
      · simp only [Bool.false_eq_true,if_false,Bool.toNat_false,Nat.sub_zero]
        unfold A
        rw [show L k=L k-1+1 by omega,run]
        exact edges c.1 _ (lawful _ _).1 (lawful _ _).2.1 _
      · simp only [if_true,Bool.toNat_true]
        rw [show L k-1=L k-2+1 by omega]
        exact edges c.1 _ (by omega) (.inr (free hk c).1) _
    refine ⟨u+v,.append q p,?_⟩
    simp only [elapsed,spent,length]
    unfold u
    omega

/-- The same trap contains the cycle, reachable from the specified
start. Its weight in the guarded pair graph is nonpositive. -/
theorem reachable (hk : 5≤k) (l : Small k x) (safe : ∀ v, passes k v x=true) :
    ∃ v w u, let y := target k v x
             Avoids k y ∧ 0<w.length ∧ target k w y=y ∧
             Path (2^k) y y u ∧ u≤0 ∧ 2*spent k w y ≤ elapsed k w := by
  let R := fun z => ∃ v, target k v x=z
  have a (z : Nat) (h : R z) : Avoids k z := by
    obtain ⟨v,rfl⟩ := h
    refine ⟨remains hk l (safe v),fun w => ?_⟩
    have p := safe (v++w)
    rw [SmallMachineReturnWord.append k x v w,Bool.and_eq_true] at p
    exact p.2
  have tail (b : Bool) (v : List Bool) (z : Nat) :
      target k (v++[b]) z=move k b (target k v z) := by
    induction v generalizing z with
    | nil => rfl
    | cons i v ih => exact ih _
  have cl : Closed k R := by
    intro z h
    obtain ⟨c,p,_⟩ := closed_avoids hk z (a z h)
    obtain ⟨v,rfl⟩ := h
    exact ⟨c,p,⟨v++[false],tail false v x⟩,
      ⟨v++[true],tail true v x⟩⟩
  obtain ⟨y,w,hy,n,_,t,b⟩ := half hk cl (x:=x) ⟨[],rfl⟩
  obtain ⟨u,p,h⟩ := path hk cl hy w
  rw [t] at p
  have s := a y hy
  obtain ⟨v,rfl⟩ := hy
  exact ⟨v,w,u,s,n,t,p,by omega,b⟩
end SmallMachineOddBudget
