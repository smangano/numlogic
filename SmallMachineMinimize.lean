import SmallMachineReserve

/-!
# Packing the remaining ones at a minimum

Consider a binary window of length r+1. If we can rotate a minimum
window and also interchange 01 at the front, a second minimization
puts all ones first. At odd width the window consists of the forced
entrance flag followed by the parities at odd offsets. The operations
below use only legal edges inside the given closed set.
-/

namespace SmallMachineMinimize
open SmallMachineProgram SmallMachineReserve SmallMachineSpacing
open SmallMachinePairCarry SmallMachineStream

variable {r x : Nat} {S : Nat → Prop} {p : Nat → Nat → Nat}

def spin (r k i : Nat) := (i+k)%(r+1)

def exchange (f : Nat → Nat) (j i : Nat) :=
  if i=j then 1 else if i=j+1 then 0 else f i

theorem spin_le (r k i : Nat) : spin r k i ≤ r := by
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))

theorem spin_add (r a b i : Nat) :
    spin r a (spin r b i) = spin r (b+a) i := by
  simp [spin,Nat.mod_add_mod,Nat.add_assoc]

theorem minimum (f : Nat → Nat) (ne : ∃ x, S x) :
    ∃ x, S x ∧ ∀ y, S y → f x ≤ f y := by
  obtain ⟨x,h⟩ := ne
  suffices ∀ n x, f x=n → S x → ∃ x, S x ∧ ∀ y, S y → f x ≤ f y from
    this _ x rfl h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x fx sx
    by_cases h : ∃ y, S y ∧ f y < n
    · obtain ⟨y,sy,lt⟩ := h
      exact ih _ lt y rfl sy
    · refine ⟨x,sx,fun y sy => ?_⟩
      rw [fx]
      exact Nat.le_of_not_lt (fun lt => h ⟨y,sy,lt⟩)

theorem spin_many
    (rot : ∀ x, S x → ∃ y, S y ∧ ∀ i≤r, p y i = p x (spin r 1 i))
    (sx : S x) (k : Nat) :
    ∃ y, S y ∧ ∀ i≤r, p y i = p x (spin r k i) := by
  induction k with
  | zero => exact ⟨x,sx,fun i hi => by rw [spin,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]⟩
  | succ k ih =>
    obtain ⟨y,sy,ey⟩ := ih
    obtain ⟨z,sz,ez⟩ := rot y sy
    refine ⟨z,sz,fun i hi => ?_⟩
    rw [ez i hi,ey _ (spin_le ..),spin_add,Nat.add_comm 1]

private theorem move
    (rot : ∀ x, S x → ∃ y, S y ∧ ∀ i≤r, p y i = p x (spin r 1 i))
    (swap : ∀ x, S x → p x 0=0 → p x 1=1 →
      ∃ y, S y ∧ ∀ i≤r, p y i = exchange (p x) 0 (spin r 2 i))
    (sx : S x) (j : Nat) (hj : j<r) (u : p x j=0) (v : p x (j+1)=1) :
    ∃ y, S y ∧ ∀ i≤r, p y i = exchange (p x) j i := by
  obtain ⟨y,sy,ey⟩ := spin_many rot sx j
  have e0 : p y 0=0 := by
    rw [ey _ (by omega),spin,Nat.zero_add,Nat.mod_eq_of_lt (by omega),u]
  have e1 : p y 1=1 := by
    rw [ey _ (by omega),spin,Nat.add_comm 1,Nat.mod_eq_of_lt (by omega),v]
  obtain ⟨z,sz,ez⟩ := swap y sy e0 e1
  obtain ⟨w,sw,ew⟩ := spin_many rot sz (r+1-(j+2))
  refine ⟨w,sw,fun i hi => ?_⟩
  rw [ew i hi,ez _ (spin_le ..),spin_add,show r+1-(j+2)+2=r+1-j by omega]
  have inv : spin r j (spin r (r+1-j) i)=i := by
    rw [spin_add,show r+1-j+j=r+1 by omega,spin,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have at0 : spin r (r+1-j) i=0 ↔ i=j := by
    constructor
    · intro h
      rw [h,spin,Nat.zero_add,Nat.mod_eq_of_lt (by omega)] at inv
      exact inv.symm
    · intro h
      rw [spin,show i+(r+1-j)=r+1 by omega,Nat.mod_self]
  have at1 : spin r (r+1-j) i=1 ↔ i=j+1 := by
    constructor
    · intro h
      rw [h,spin,Nat.add_comm 1,Nat.mod_eq_of_lt (by omega)] at inv
      exact inv.symm
    · intro h
      rw [spin,show i+(r+1-j)=1+(r+1) by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  simp only [exchange,at0,at1,Nat.zero_add,ey _ (spin_le ..),inv]

private def moment (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => moment f n + n*f n

private theorem improves {f g : Nat → Nat} {j : Nat} (hj : j<r)
    (u : f j=0) (v : f (j+1)=1) (eq : ∀ i≤r, g i=exchange f j i) :
    moment g (r+1) < moment f (r+1) := by
  have before (i : Nat) (hi : i≤j) : moment g i = moment f i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e : g i=f i := by rw [eq _ (by omega),exchange,if_neg (by omega),if_neg (by omega)]
      rw [moment,moment,ih (by omega),e]
  have after (n : Nat) (lo : j+2≤n) (hi : n≤r+1) : moment g n < moment f n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases e : n=j+1
      · subst n
        have gj := eq j (by omega)
        have gj' := eq (j+1) (by omega)
        simp [exchange] at gj gj'
        simp only [moment,before j (by omega),gj,gj',u,v,Nat.mul_one,Nat.mul_zero]
        omega
      · have eg : g n=f n := by
          rw [eq _ (by omega),exchange,if_neg (by omega),if_neg (by omega)]
        rw [moment,moment,eg]
        exact Nat.add_lt_add_right (ih (by omega) (by omega)) _
  exact after _ (by omega) (by omega)

/-- The all-ones prefix follows from local exchanges. The final two
rotations in the swap hypothesis allow a two-step implementation. -/
theorem packed (_pos : 0<r) (ne : ∃ x, S x)
    (bits : ∀ x, S x → ∀ i≤r, p x i≤1)
    (rot : ∀ x, S x → ∃ y, S y ∧ ∀ i≤r, p y i = p x (spin r 1 i))
    (swap : ∀ x, S x → p x 0=0 → p x 1=1 →
      ∃ y, S y ∧ ∀ i≤r, p y i = exchange (p x) 0 (spin r 2 i)) :
    ∃ x, S x ∧ ∀ i<r, p x (i+1) ≤ p x i := by
  obtain ⟨x,sx,min⟩ := minimum (fun x => moment (p x) (r+1)) ne
  refine ⟨x,sx,fun i hi => ?_⟩
  apply Nat.le_of_not_lt
  intro h
  have b := bits x sx (i+1) (by omega)
  have u : p x i=0 := by omega
  have v : p x (i+1)=1 := by omega
  obtain ⟨y,sy,e⟩ := move rot swap sx i hi u v
  exact Nat.not_lt_of_ge (min y sy) (improves hi u v e)

structure Closed (r : Nat) (S : Nat → Prop) : Prop where
  pos : 0<r
  bound : ∀ x, S x → x<2^(2*r+1)
  succ : ∀ x, S x → ∀ a, a<2 → (a≠0 ∨ delta (2^(2*r+1)) x=false) →
    S (pair (2^(2*r+1)) x a)

def q (x i : Nat) := bit x (2*i+1)
def F (r x : Nat) := forced (2*r+1) x + count x 1 r

def W (r x : Nat) : Nat → Nat
  | 0 => forced (2*r+1) x
  | i+1 => q x i

def Least (r : Nat) (S : Nat → Prop) (x : Nat) :=
  S x ∧ ∀ y, S y → F r x ≤ F r y

theorem bit_le (x i : Nat) : bit x i ≤ 1 := by
  induction i generalizing x with
  | zero => rw [bit]; omega
  | succ i ih => rw [bit]; exact ih _

theorem window_le (r x i : Nat) : W r x i ≤ 1 := by
  cases i with
  | zero => rw [W]; have := forced_le (2*r+1) x; omega
  | succ i => exact bit_le _ _

private theorem rotate_tail (pos : 0<r) (x a i : Nat) (hi : i<r) :
    W r (pair (2^(2*r+1)) x a) (i+1) =
      if i+1=r then delayedBit (2*r+1) x a else W r x (i+2) := by
  rw [W,W,q,q,shift_bit (by omega) _ _ _ (by omega)]
  unfold delayedBit
  split <;> split <;> first | rfl | omega | (congr 1; omega)

private theorem balance (pos : 0<r) (x a : Nat) :
    F r (pair (2^(2*r+1)) x a) + forced (2*r+1) x + bit x 1 =
      F r x + delayedBit (2*r+1) x a + forced (2*r+1) (pair (2^(2*r+1)) x a) := by
  have h := shift (k:=2*r+1) (by omega) x a
  rw [show (2*r+1)%2=1 by omega,show (2*r+1)/2=r by omega] at h
  unfold F delayedBit
  omega

private theorem keep (h : Least r S x) {y : Nat} (sy : S y) (le : F r y≤F r x) :
    Least r S y := ⟨sy,fun z sz => Nat.le_trans le (h.2 z sz)⟩

/-- Minimize the delayed bit whenever free. At a minimum the two
potential decreases must vanish, so the binary window rotates. -/
theorem rotate (C : Closed r S) (h : Least r S x) :
    ∃ a, a<2 ∧ (a≠0 ∨ delta (2^(2*r+1)) x=false) ∧
      Least r S (pair (2^(2*r+1)) x a) ∧
      ∀ i ≤ r, W r (pair (2^(2*r+1)) x a) i = W r x (spin r 1 i) := by
  have pos := C.pos
  obtain ⟨a,ha,ok,le⟩ : ∃ a, a<2 ∧ (a≠0 ∨ delta (2^(2*r+1)) x=false) ∧
      delayedBit (2*r+1) x a ≤ forced (2*r+1) x := by
    cases e : delta (2^(2*r+1)) x
    · exact ⟨choose (2*r+1) x 0,by unfold choose; split <;> decide,.inr rfl,
        by simp [delayedBit,hit]⟩
    · exact ⟨1,by decide,.inl (by decide),by rw [forced,e]; exact bit_le _ _⟩
  have sy := C.succ x h.1 a ha ok
  have ge := h.2 _ sy
  have eq := balance pos x a
  have p := paid (k:=2*r+1) (by omega) x a
  refine ⟨a,ha,ok,keep h sy (by omega),fun i hi => ?_⟩
  cases i with
  | zero =>
    rw [show spin r 1 0=1 by rw [spin,Nat.mod_eq_of_lt (by omega)],W,W,q]
    simp only [Nat.mul_zero,Nat.zero_add]
    omega
  | succ i =>
    rw [rotate_tail pos _ _ _ (by omega)]
    split
    · rename_i e
      rw [e,spin,Nat.mod_self,W]
      omega
    · rw [spin,Nat.mod_eq_of_lt (by omega)]

private theorem swap_step (C : Closed r S) (h : Least r S x)
    (first : W r x 0=0) (second : W r x 1=1) :
    ∃ a, a<2 ∧ delta (2^(2*r+1)) (pair (2^(2*r+1)) x a)=false ∧
      Least r S (pair (2^(2*r+1)) x a) ∧
      ∀ i ≤ r, W r (pair (2^(2*r+1)) x a) i = exchange (W r x) 0 (spin r 1 i) := by
  have pos := C.pos
  rw [W] at first
  change bit x 1=1 at second
  have free : delta (2^(2*r+1)) x=false := by
    unfold forced at first
    cases e : delta (2^(2*r+1)) x <;> simp [e] at first ⊢
  have hq : 2^(2*r+1)%4=0 := Nat.mod_eq_zero_of_dvd
    (Nat.pow_dvd_pow 2 (show 2≤2*r+1 by omega))
  obtain ⟨a,ha,e⟩ : ∃ a, a<2 ∧ delta (2^(2*r+1)) (pair (2^(2*r+1)) x a)=false := by
    rcases free_successor hq (C.bound x h.1) with h0|h1
    · exact ⟨0,by decide,h0⟩
    · exact ⟨1,by decide,h1⟩
  have sy := C.succ x h.1 a ha (.inr free)
  have ge := h.2 _ sy
  have eq := balance pos x a
  have b : delayedBit (2*r+1) x a≤1 := bit_le _ _
  have f : forced (2*r+1) (pair (2^(2*r+1)) x a)=0 := by simp [forced,e]
  refine ⟨a,ha,e,keep h sy (by omega),fun i hi => ?_⟩
  cases i with
  | zero =>
    rw [spin,Nat.mod_eq_of_lt (by omega),W,f]
    rfl
  | succ i =>
    rw [rotate_tail pos _ _ _ (by omega)]
    split
    · rename_i e
      rw [e,spin,Nat.mod_self,exchange,if_pos rfl]
      omega
    · rw [spin,Nat.mod_eq_of_lt (by omega),exchange,if_neg (by omega),if_neg (by omega)]

private theorem prefix_bound (r x n : Nat) :
    forced (2*r+1) x + count x 1 n ≤ n+1 := by
  induction n with
  | zero => exact window_le r x 0
  | succ n ih =>
    rw [count]
    have := bit_le x (2*n+1)
    omega

private theorem stop {i : Nat} (hi : i≤r) (h : W r x i=0)
    (sorted : ∀ j<r, W r x (j+1) ≤ W r x j) : F r x ≤ i := by
  have step (n : Nat) (lo : i≤n) (up : n≤r) :
      W r x n=0 ∧ forced (2*r+1) x + count x 1 n ≤ i := by
    induction n with
    | zero =>
      have : i=0 := by omega
      subst i
      rw [W] at h
      simp [count,h,W]
    | succ n ih =>
      rw [count]
      have e : W r x (n+1) = bit x (2*n+1) := rfl
      by_cases d : i=n+1
      · subst i
        have := prefix_bound r x n
        omega
      · have := ih (by omega) (by omega)
        have := sorted n (by omega)
        omega
  exact (step _ hi (by omega)).2

/-- Choose a minimum with every remaining one at the front. -/
theorem packed_odd (C : Closed r S) (ne : ∃ x, S x) :
    ∃ x, Least r S x ∧ F r x ≤ r+1 ∧ ∀ i < F r x, W r x i = 1 := by
  have m : ∃ x, Least r S x := minimum (F r) ne
  obtain ⟨x,h,sorted⟩ := packed (p:=W r) C.pos m
    (fun x _ i _ => window_le r x i)
    (fun x hx => by
      obtain ⟨_,_,_,hy,ey⟩ := rotate C hx
      exact ⟨_,hy,ey⟩)
    (fun x hx u v => by
      obtain ⟨_,_,_,hy,ey⟩ := swap_step C hx u v
      obtain ⟨_,_,_,hz,ez⟩ := rotate C hy
      refine ⟨_,hz,fun i hi => ?_⟩
      rw [ez i hi,ey _ (spin_le ..),spin_add])
  have bound : F r x ≤ r+1 := prefix_bound r x _
  refine ⟨x,h,bound,fun i hi => ?_⟩
  have b := window_le r x i
  by_cases z : W r x i=0
  · have := stop (by omega) z sorted
    omega
  · omega

theorem forced_iff (r x : Nat) :
    W r x 0=1 ↔ delta (2^(2*r+1)) x=true := by
  rw [W,forced]
  cases delta (2^(2*r+1)) x <;> decide

/-- In every nonempty forward-closed set at odd width a minimum
window has at most three ones, independently of width. -/
theorem at_most_three (C : Closed r S) (ne : ∃ x, S x) :
    ∃ x, Least r S x ∧ F r x ≤ 3 := by
  obtain ⟨x,h,bound,ones⟩ := packed_odd C ne
  refine ⟨x,h,?_⟩
  apply Nat.le_of_not_lt
  intro big
  obtain ⟨a,ha,oa,hy,ey⟩ := rotate C h
  obtain ⟨b,hb,ob,hz,ez⟩ := rotate C hy
  obtain ⟨c,hc,oc,hw,ew⟩ := rotate C hz
  have even : 2^(2*r+1)%2=0 := Nat.mod_eq_zero_of_dvd
    (Nat.pow_dvd_pow 2 (show 1≤2*r+1 by omega))
  have no := SmallMachineGuard.no_four even (C.bound _ h.1) (C.bound _ hy.1)
    (C.bound _ hz.1) (C.bound _ hw.1) ha hb hc oa ob oc rfl rfl rfl
  have one (i : Nat) (hi : i<3) : spin r 1 i=i+1 := Nat.mod_eq_of_lt (by omega)
  simp only [← forced_iff,← Bool.not_eq_true] at no
  rcases no with n|n|n|n
  · exact n (ones 0 (by omega))
  · apply n
    rw [ey _ (by omega),one _ (by omega),ones _ (by omega)]
  · apply n
    rw [ez _ (by omega),one _ (by omega),ey _ (by omega),one _ (by omega),ones _ (by omega)]
  · apply n
    rw [ew _ (by omega),one _ (by omega),ez _ (by omega),one _ (by omega),
      ey _ (by omega),one _ (by omega),ones _ (by omega)]

section Fork
open SmallMachineFiveArithmetic
variable {Q y z a b : Nat}

private theorem odd_eval (ho : x%2=1) : rule false x = (3*x+1)/2 := by
  have h := shortcut (x/2)
  rw [show 2*(x/2)+1 = x by omega] at h
  omega

private theorem wrap {u : Nat} (lt : u<2*Q) : u%Q=u ∨ u%Q+Q=u := by
  by_cases h : u<Q
  · exact .inl (Nat.mod_eq_of_lt h)
  right
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

private theorem entering (lt : x<Q) (step : nextLow Q x 0=y) (fy : delta Q y=true) :
    2*y=3*x+1 := by
  simp only [delta,decide_eq_true_eq] at fy
  rw [nextLow,Nat.mul_zero,Nat.add_zero] at step
  rcases Nat.mod_two_eq_zero_or_one x with e|o
  · rw [rule,if_pos e,Nat.mod_eq_of_lt (by omega)] at step
    omega
  rw [odd_eval o] at step
  have := wrap (Q:=Q) (u:=(3*x+1)/2) (by omega)
  omega

/-- If one branch enters a forced residue below 3Q/4, the other
middle tick is exactly Q/2 higher and wraps to a residue Q/4 lower. -/
theorem lower {y' a' : Nat} (even : Q%4=0) (lt : x<Q)
    (ba : a<2) (ba' : a'<2) (s : pair Q x a=y) (s' : pair Q x a'=y')
    (fy : delta Q y=true) (free : delta Q y'=false) (low : 4*y<3*Q) :
    4*y'+Q=4*y := by
  have ne : a≠a' := by
    rintro rfl
    rw [← s, s', free] at fy
    contradiction
  have nlt : nextLow Q x a<Q := Nat.mod_lt _ (by omega)
  have ent := entering nlt s fy
  have shift : nextLow Q x 1 = (nextLow Q x 0 + Q/2)%Q := by
    simp only [nextLow,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.mod_add_mod]
  have diff : nextLow Q x a' = nextLow Q x a + Q/2 := by
    rcases show a=0 ∨ a=1 by omega with h|h
    · rw [h,show a'=1 by omega,shift,Nat.mod_eq_of_lt (by rw [h] at ent; omega)]
    · rw [h,shift] at ent
      have l : nextLow Q x 0<Q := Nat.mod_lt _ (by omega)
      have e := wrap (Q:=Q) (u:=nextLow Q x 0+Q/2) (by omega)
      rw [h,show a'=0 by omega,shift]
      omega
  simp only [delta,decide_eq_true_eq] at fy
  have odd : (nextLow Q x a+Q/2)%2=1 := by omega
  unfold pair at s'
  rw [diff,nextLow,odd_eval odd,Nat.mul_zero,Nat.add_zero,
    Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at s'
  omega

theorem branch {y' z' : Nat} (o : y'%2=1) (fy : delta Q y=true)
    (low : 4*y<3*Q) (gap : 4*y'+Q=4*y)
    (bb : b<2) (step : pair Q y' b=z') (fz : delta Q z'=true)
    (upper : 9*z'+5<7*Q) : False := by
  have nlt : nextLow Q y' b<Q := Nat.mod_lt _ (by omega)
  have ent := entering nlt step fz
  simp only [delta,decide_eq_true_eq] at fy fz
  rw [nextLow,odd_eval o] at ent
  rcases show b=0 ∨ b=1 by omega with h|h
  · rw [h,Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)] at ent
    omega
  rw [h,Nat.mul_one,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at ent
  omega

end Fork


private theorem div4 (pos : 0<r) : 2^(2*r+1)%4=0 :=
  Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 2≤2*r+1 by omega))

private theorem forced_step (C : Closed r S) (h : Least r S x) (u : W r x 0=1)
    (v : W r x 1=1) :
    ∃ y, Least r S y ∧ 4*y+3*2^(2*r+1)=9*x+5 ∧
      ∀ i<r, W r y i=W r x (i+1) := by
  have pos := C.pos
  obtain ⟨a,ha,ok,hy,ey⟩ := rotate C h
  have drop (i : Nat) (hi : i<r) :
      W r (pair (2^(2*r+1)) x a) i=W r x (i+1) := by
    rw [ey i (by omega),spin,Nat.mod_eq_of_lt (by omega)]
  have hy' := (forced_iff ..).mp ((drop 0 pos).trans v)
  have even : 2^(2*r+1)%2=0 := by have := div4 pos; omega
  exact ⟨_,hy,SmallMachineGuard.consecutive even (C.bound _ h.1) ha ok rfl
    ((forced_iff ..).mp u) hy',drop⟩

private theorem triple_low (C : Closed r S) (h : Least r S x) (room : 2≤r)
    (u : W r x 0=1) (v : W r x 1=1) (w : W r x 2=1) :
    4*x<3*2^(2*r+1) := by
  obtain ⟨y,hy,e,d⟩ := forced_step C h u v
  obtain ⟨z,hz,e',_⟩ := forced_step C hy ((d 0 C.pos).trans v) ((d 1 room).trans w)
  have := C.bound _ hz.1
  omega

/-- Three ones can be packed after the last bit. Rotation realizes
three forced entrances there. Exchanging the first two bits must
realize two of them on the other branch, which is impossible. -/
theorem at_most_two (C : Closed r S) (ne : ∃ x, S x) :
    ∃ x, Least r S x ∧ F r x ≤ 2 := by
  obtain ⟨s,hs,bound,ones⟩ := packed_odd C ne
  refine ⟨s,hs,?_⟩
  apply Nat.le_of_not_lt
  intro big
  have room : 2≤r := by omega
  obtain ⟨x,hx,ex⟩ := spin_many (p:=W r) (S:=Least r S)
    (fun x hx => by
      obtain ⟨_,_,_,hy,ey⟩ := rotate C hx
      exact ⟨_,hy,ey⟩) hs r
  obtain ⟨a,ha,ok,hy,ey⟩ := rotate C hx
  have first (i : Nat) (hi : i≤2) : W r (pair (2^(2*r+1)) x a) i=1 := by
    rw [ey _ (by omega),ex _ (spin_le ..),spin_add,Nat.add_comm 1,spin,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega),ones _ (by omega)]
  have fy := (forced_iff ..).mp (first 0 (by decide))
  have low := triple_low C hy room (first 0 (by decide)) (first 1 (by decide))
    (first 2 (by decide))
  have zero : W r x 0=0 := by
    have small := window_le r x 0
    by_cases o : W r x 0=1
    · have fx := (forced_iff ..).mp o
      have even : 2^(2*r+1)%2=0 := by have := div4 C.pos; omega
      have eq := SmallMachineGuard.consecutive (y:=pair (2^(2*r+1)) x a) even (C.bound _ hx.1) ha ok rfl fx fy
      simp only [delta,decide_eq_true_eq] at fx
      omega
    · omega
  have space : 3≤r := by
    rw [ex _ (by omega),spin,Nat.zero_add,Nat.mod_eq_of_lt (by omega)] at zero
    by_cases lt : r<F r s
    · have := ones _ lt
      omega
    · omega
  have head (i : Nat) (hi : i≤2) : W r x (i+1)=1 := by
    have e := first i hi
    rwa [ey _ (by omega),spin,Nat.mod_eq_of_lt (by omega)] at e
  obtain ⟨a',ha',free,hy',ey'⟩ := swap_step C hx zero (head 0 (by decide))
  have gap := lower (div4 C.pos) (C.bound _ hx.1) ha ha' rfl rfl fy free low
  have next (i : Nat) (lo : 1≤i) (hi : i≤2) :
      W r (pair (2^(2*r+1)) x a') i=1 := by
    rw [ey' _ (by omega),spin,Nat.mod_eq_of_lt (by omega),exchange,
      if_neg (by omega),if_neg (by omega),head _ hi]
  obtain ⟨b,hb,_,hz,ez⟩ := rotate C hy'
  have both (i : Nat) (hi : i≤1) :
      W r (pair (2^(2*r+1)) (pair (2^(2*r+1)) x a') b) i=1 := by
    rw [ez _ (by omega),spin,Nat.mod_eq_of_lt (by omega),next _ (by omega) (by omega)]
  have fz := (forced_iff ..).mp (both 0 (by decide))
  obtain ⟨w,hw,ew,_⟩ := forced_step C hz (both 0 (by decide)) (both 1 (by decide))
  have lt := C.bound _ hw.1
  have odd : pair (2^(2*r+1)) x a' % 2=1 := by
    simp only [delta,decide_eq_true_eq] at fy
    have e : 2^(2*r+1)%8=0 := Nat.mod_eq_zero_of_dvd
      (Nat.pow_dvd_pow 2 (show 3≤2*r+1 by omega))
    omega
  exact branch odd fy low gap hb rfl fz (by omega)

/-- At most one of the actual parities at odd offsets need be odd.
If there is one, packing places it at offset 1. -/
theorem at_most_one_odd_offset (C : Closed r S) (ne : ∃ x, S x) :
    ∃ x, Least r S x ∧ count x 1 r ≤ 1 ∧ (count x 1 r=1 ↔ F r x=2) ∧
      (F r x=2 → forced (2*r+1) x=1 ∧ bit x 1=1 ∧
        2*2^(2*r+1)≤3*x+1 ∧ 9*x+5<7*2^(2*r+1)) := by
  obtain ⟨x,h,_,ones⟩ := packed_odd C ne
  obtain ⟨y,hy,small⟩ := at_most_two C ne
  have le := Nat.le_trans (h.2 _ hy.1) small
  have eq : F r x=forced (2*r+1) x + count x 1 r := rfl
  have top : forced (2*r+1) x≤1 := window_le r x 0
  have nonzero (pos : 0<F r x) : forced (2*r+1) x=1 := ones 0 pos
  refine ⟨x,h,?_,?_,fun two => ?_⟩
  · by_cases z : F r x=0
    · omega
    have := nonzero (by omega)
    omega
  · constructor
    · intro e
      have := nonzero (by omega)
      omega
    · omega
  have first := ones 0 (by omega)
  have second := ones 1 (by omega)
  obtain ⟨z,hz,e,_⟩ := forced_step C h first second
  have lt := C.bound _ hz.1
  have fx := (forced_iff ..).mp first
  simp only [delta,decide_eq_true_eq] at fx
  exact ⟨first,second,fx.2,by omega⟩

end SmallMachineMinimize
