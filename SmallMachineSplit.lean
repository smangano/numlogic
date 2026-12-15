import SmallMachineOrdinaryBound

/-!
# Exact separation of control words and ordinary fixed points

After factoring out the common initial ticks, opposite first controls
contribute opposite parities. All later corrections have an extra
factor of two. For loops at the same state the affine identity transfers
this separation to the ordinary fixed points, without the control terms.
-/

namespace SmallMachineSplit
open SmallMachineSingle SmallMachineReturnWord SmallMachineOddBudget SmallMachineAffineCycle

variable {k x n : Nat} {u v w : List Bool} {a b : Bool} {z : Int}

/-- Exact divisibility by a power of two, including for negative integers. -/
def ExactTwo (n : Nat) (z : Int) := ∃ d : Int, d%2=1 ∧ z=2^n*d

theorem ExactTwo.ne (h : ExactTwo n z) : z ≠ 0 := by
  obtain ⟨d,odd,rfl⟩ := h
  exact Int.mul_ne_zero (Int.pow_ne_zero (by decide)) (by omega)

private theorem mul3 (n : Nat) (z : Int) : (3^n*z)%2=z%2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ',Int.mul_assoc]
    omega

private theorem mul2 (hn : 0<n) (z : Int) : (2^n*z)%2=0 := by
  rw [show n=n-1+1 by omega,Int.pow_succ',Int.mul_assoc]
  omega

private theorem long (hk : 5≤k) (b : Bool) : 0<length k b := by
  cases b <;> simp only [length,L,Bool.toNat_false,Bool.toNat_true] <;> omega

private theorem oddJoin {q : Nat} (hn : 0<n) (s t : Additive) :
    (join n q s t).control%2 = s.control%2 := by
  dsimp only [join]
  have h := mul3 q s.control
  have h' := mul2 hn t.control
  omega

private theorem firstBlock (n x a : Nat) :
    (block k (n+1) x a).control%2 = (a:Int)%2 := by
  rw [block]
  rw [oddJoin (by decide),oddJoin (by decide)]
  dsimp only [tick]
  omega

theorem first (hk : 5≤k) (x : Nat) (b : Bool) (w : List Bool) :
    (terms k (b::w) x).control%2 = ((if b then 1-wire k x else wire k x : Nat):Int)%2 := by
  rw [terms]
  rw [oddJoin (long hk b)]
  unfold moveTerms
  have pos := long hk b
  unfold length at pos
  rw [show L k-b.toNat=L k-b.toNat-1+1 by omega]
  exact firstBlock _ _ _

/-- Numerator of the difference after normalizing each control coefficient
by its own odd multiplier. -/
def gap (k x : Nat) (v w : List Bool) : Int :=
  (terms k v x).control*3^spent k w x - (terms k w x).control*3^spent k v x

theorem stepGap (k x : Nat) (a : Bool) (v w : List Bool) :
    gap k x (a::v) (a::w) =
      2^length k a * 3^paid k x a * gap k (move k a x) v w := by
  simp only [gap,terms,spent,join,Int.pow_add]
  grind

theorem initial (hk : 5≤k) (x : Nat) (v w : List Bool) (h : a ≠ b) :
    gap k x (a::v) (b::w)%2=1 := by
  have f := first hk x a v
  have g := first hk x b w
  have l := (lawful k x).1
  unfold gap
  rw [Int.mul_comm (terms k (a::v) x).control,Int.mul_comm (terms k (b::w) x).control]
  have m := mul3 (spent k (b::w) x) (terms k (a::v) x).control
  have r := mul3 (spent k (a::v) x) (terms k (b::w) x).control
  cases a <;> cases b <;> simp at h f g <;> omega

private theorem scale {p q : Nat} (h : ExactTwo n z) :
    ExactTwo (p+n) (2^p*3^q*z) := by
  obtain ⟨d,odd,rfl⟩ := h
  refine ⟨3^q*d,(mul3 _ _).trans odd,?_⟩
  rw [Int.pow_add]
  grind

/-- The split is exact even if there is no return, or the two suffixes
have different elapsed times and different odd counts. -/
theorem separate (hk : 5≤k) (x : Nat) (u v w : List Bool) (h : a ≠ b) :
    ExactTwo (elapsed k u) (gap k x (u++a::v) (u++b::w)) := by
  induction u generalizing x with
  | nil =>
    exact ⟨_,initial hk x v w h,by simp [elapsed]⟩
  | cons t u ih =>
    rw [List.cons_append,List.cons_append,stepGap,elapsed]
    exact scale (ih (move k t x))

/-- With equal odd counts the unnormalized control coefficients
themselves have an exact separation. -/
theorem control (hk : 5≤k) (h : a ≠ b)
    (same : spent k (u++a::v) x=spent k (u++b::w) x) :
    ExactTwo (elapsed k u) ((terms k (u++a::v) x).control - (terms k (u++b::w) x).control) := by
  induction u generalizing x with
  | nil =>
    refine ⟨(terms k (a::v) x).control - (terms k (b::w) x).control,?_,by simp [elapsed]⟩
    have f := first hk x a v
    have g := first hk x b w
    have l := (lawful k x).1
    cases a <;> cases b <;> simp at h f g <;> omega
  | cons t u ih =>
    simp only [List.cons_append,spent,Nat.add_right_inj] at same
    simp only [List.cons_append,elapsed,terms,join,same]
    rw [show ∀ (p r s : Int), p+r-(p+s)=r-s from by intros; omega,← Int.mul_sub]
    simpa using (scale (p:=length k t) (q:=0) (ih same))

theorem elapsed_append (k : Nat) (u v : List Bool) :
    elapsed k (u++v)=elapsed k u+elapsed k v := by
  induction u <;> simp [elapsed, *, Nat.add_assoc]

/-- Signed denominator of the ordinary affine fixed point. -/
def D (k x : Nat) (w : List Bool) : Int := 2^elapsed k w-3^spent k w x

theorem D_odd (hk : 5≤k) (x : Nat) (a : Bool) (v : List Bool) :
    D k x (a::v)%2=1 := by
  have h := mul2 (Nat.add_pos_left (long hk a) (elapsed k v)) 1
  have j := mul3 (spent k (a::v) x) 1
  simp only [Int.mul_one] at h j
  unfold D
  rw [elapsed]
  omega

/-- Numerator of the difference of ordinary fixed points with denominators
left uncancelled. The denominators are odd for nonempty words. -/
def cross (k x : Nat) (v w : List Bool) : Int :=
  (terms k v x).ordinary*D k x w - (terms k w x).ordinary*D k x v

theorem closedCross (hk : 5≤k) (p : target k v x=x) (q : target k w x=x) :
    cross k x v w=2^k*((terms k w x).control*D k x v - (terms k v x).control*D k x w) := by
  have g : D k x v * x = (terms k v x).ordinary + 2^k*(terms k v x).control := cycle hk p
  have j : D k x w * x = (terms k w x).ordinary + 2^k*(terms k w x).control := cycle hk q
  unfold cross
  grind

/-- Two loops from the same state, agreeing through u then diverging,
give ordinary fixed points whose difference has exact 2-adic valuation
k + elapsed k u. No positivity or contraction premise is needed. -/
theorem cycles (hk : 5≤k) (h : a ≠ b)
    (p : target k (u++a::v) x=x) (q : target k (u++b::w) x=x) :
    ExactTwo (k+elapsed k u) (cross k x (u++a::v) (u++b::w)) := by
  obtain ⟨d,odd,eq⟩ := separate hk x u v w h
  refine ⟨d + 2^elapsed k (a::v) * (terms k (u++b::w) x).control
      - 2^elapsed k (b::w) * (terms k (u++a::v) x).control,?_,?_⟩
  · have s : 0<elapsed k (a::v) := Nat.add_pos_left (long hk a) _
    have t : 0<elapsed k (b::w) := Nat.add_pos_left (long hk b) _
    have i := mul2 s (terms k (u++b::w) x).control
    have j := mul2 t (terms k (u++a::v) x).control
    omega
  · rw [closedCross hk p q]
    unfold D
    unfold gap at eq
    simp only [elapsed_append,Int.pow_add]
    grind

theorem pivot (hk : 5≤k)
    (p : target k (false::v) x=x) (q : target k (true::w) x=x) :
    ExactTwo k (cross k x (false::v) (true::w)) := by
  exact cycles (u:=[]) (v:=v) (w:=w) hk (by decide : false ≠ true) p q

/-- For two walks with a common endpoint, equal odd counts let us cancel
the starting term. Different elapsed times leave an endpoint correction. -/
theorem endpoint (hk : 5≤k) (h : a ≠ b)
    (same : spent k (u++a::v) x=spent k (u++b::w) x)
    (hit : target k (u++a::v) x=target k (u++b::w) x) :
    ExactTwo (k+elapsed k u)
      ((terms k (u++a::v) x).ordinary - (terms k (u++b::w) x).ordinary -
      ((2:Int)^elapsed k (u++a::v) - 2^elapsed k (u++b::w)) * target k (u++a::v) x) := by
  obtain ⟨d,odd,eq⟩ := control hk h same
  refine ⟨-d,by omega,?_⟩
  have p := walk hk (u++a::v) x
  have q := walk hk (u++b::w) x
  unfold Exact at p q
  rw [Int.pow_add,Int.sub_mul,p,hit,q,same]
  grind

/-- With matching elapsed times as well, the ordinary increments of
two merging paths have an exact separation. Neither path need be a loop. -/
theorem merge (hk : 5≤k) (h : a ≠ b)
    (same : spent k (u++a::v) x=spent k (u++b::w) x)
    (time : elapsed k (u++a::v)=elapsed k (u++b::w))
    (hit : target k (u++a::v) x=target k (u++b::w) x) :
    ExactTwo (k+elapsed k u)
      ((terms k (u++a::v) x).ordinary - (terms k (u++b::w) x).ordinary) := by
  simpa only [time,Int.sub_self,Int.zero_mul,Int.sub_zero] using endpoint hk h same hit

end SmallMachineSplit
