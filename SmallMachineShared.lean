import SmallMachinePhase
import SmallMachineRepay

/-!
# Same-weight returns at two adjacent switch positions

At modulus 2Q only pair starts below Q are used. At modulus Q we
forbid control 1 at an odd start with 3x+1<Q. Moving the grouping
by one tick identifies these two restrictions. A path's weight
changes only by a difference of endpoint parities.
-/

namespace SmallMachineShared
open SmallMachinePairCarry SmallMachineFiveArithmetic SmallMachineSpacing
open SmallMachineReturns SmallMachineRepay

variable {Q x y m n a b : Nat} {u v : Int}

def project (Q m : Nat) := rule false m % Q
def parity (m : Nat) : Int := (m%2 : Nat)

def permit (Q x a : Nat) : Prop :=
  (a≠0 ∨ delta Q x=false) ∧ (a=0 ∨ x%2=0 ∨ Q≤3*x+1)

private theorem odd (o : x%2=1) : 2*rule false x=3*x+1 := by
  have h := shortcut (x/2)
  rw [show 2*(x/2)+1=x by omega] at h
  omega

private theorem wrap {z : Nat} (lt : z<2*Q) :
    z%Q=z ∨ z%Q+Q=z := by
  by_cases h : z<Q
  · exact .inl (Nat.mod_eq_of_lt h)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    right; omega

private theorem modstep (lt : x<Q) (ev : Q%2=0) (ha : a<2) :
    (project (2*Q) (x+Q*a)<Q ↔ permit Q x a) ∧
    project (2*Q) (x+Q*a)%Q = nextLow Q x a := by
  unfold project permit nextLow
  simp only [delta,decide_eq_false_iff_not]
  rcases show a=0 ∨ a=1 by omega with rfl|rfl
  · simp only [Nat.mul_zero,Nat.add_zero]
    have t : rule false x<2*Q := by
      rcases Nat.mod_two_eq_zero_or_one x with e|e
      · rw [rule,if_pos e]; omega
      · have := odd e; omega
    rw [Nat.mod_eq_of_lt t]
    rcases Nat.mod_two_eq_zero_or_one x with e|e
    · rw [rule,if_pos e]; omega
    · have := odd e; simp [e]; omega
  · simp only [Nat.mul_one]
    rcases Nat.mod_two_eq_zero_or_one x with e|e
    · rw [show rule false x=x/2 by rw [rule,if_pos e],
        show rule false (x+Q)=x/2+Q/2 by rw [rule,if_pos (by omega)]; omega,
        Nat.mod_eq_of_lt (show x/2+Q/2<2*Q by omega)]
      omega
    · have e₁ := odd e
      have e₂ := odd (x:=x+Q) (by omega)
      have h := wrap (Q:=2*Q) (z:=rule false (x+Q)) (by omega)
      refine ⟨by simp [e]; have := Nat.mod_lt (rule false (x+Q)) (show 0<2*Q by omega); omega,?_⟩
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left Q 2),
          show rule false (x+Q)=rule false x+Q/2+Q by omega,Nat.add_mod_right]

theorem control (lt : x<Q) (ev : Q%2=0) (ha : a<2) :
    project (2*Q) (x+Q*a)<Q ↔ permit Q x a := (modstep lt ev ha).1

theorem shift (lm : m<Q) (ha : a<2) :
    ∃ b, b<2 ∧ nextLow (2*Q) m b = project Q m+Q*a := by
  have t : rule false m<2*Q := by
    rcases Nat.mod_two_eq_zero_or_one m with e|e
    · rw [rule,if_pos e]; omega
    · have := odd e; omega
  have h := Nat.mod_lt (rule false m) (show 0<Q by omega)
  simp only [nextLow,Nat.mul_div_cancel_left _ (by decide : 0<2),project]
  rcases wrap t with e|e <;> rcases show a=0 ∨ a=1 by omega with rfl|rfl
  · exact ⟨0,by decide,by simp [Nat.mod_eq_of_lt t,e]⟩
  · exact ⟨1,by decide,by simp only [Nat.mul_one]; rw [Nat.mod_eq_of_lt (by omega),e]⟩
  · refine ⟨1,by decide,?_⟩
    rw [Nat.mul_one,Nat.mul_zero,Nat.add_zero,
      show rule false m+Q=rule false m%Q+2*Q by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact ⟨0,by decide,by rw [Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.mod_eq_of_lt t,e]⟩

theorem unshift (lm : m<Q) (b : Nat) :
    ∃ a, a<2 ∧ nextLow (2*Q) m b = project Q m+Q*a := by
  let z := nextLow (2*Q) m b
  have lt : z<2*Q := Nat.mod_lt _ (by omega)
  have e : z%Q=project Q m := by
    rw [show z=nextLow (2*Q) m b by rfl,nextLow,project,
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left Q 2),
      Nat.mul_div_cancel_left _ (by decide),Nat.add_mul_mod_self_left]
  rcases wrap lt with t|t
  · exact ⟨0,by decide,by rw [Nat.mul_zero,Nat.add_zero,← e,t]⟩
  · exact ⟨1,by decide,by rw [Nat.mul_one,← e,t]⟩

/-- A weighted walk at the smaller width with one extra guard. -/
inductive Low (Q : Nat) : Nat → Nat → Int → Prop
  | nil {x : Nat} (lt : x<Q) : Low Q x x 0
  | edge {x a : Nat} (lt : x<Q) (ha : a<2) (ok : permit Q x a) :
    Low Q x (pair Q x a) (weight x (nextLow Q x a))
  | append {x y z : Nat} {u v : Int} :
    Low Q x y u → Low Q y z v → Low Q x z (u+v)

/-- A weighted walk at the larger width, keeping the pair starts
and the final vertex in the lower half. The middle is unrestricted. -/
inductive High (Q : Nat) : Nat → Nat → Int → Prop
  | nil {m : Nat} (lt : m<Q) : High Q m m 0
  | edge {m b : Nat} (lt : m<Q) (hb : b<2) (keep : pair (2*Q) m b<Q) :
    High Q m (pair (2*Q) m b) (weight m (nextLow (2*Q) m b))
  | append {x y z : Nat} {u v : Int} :
    High Q x y u → High Q y z v → High Q x z (u+v)

theorem Low.path (h : Low Q x y u) : Path Q x y u := by
  induction h with
  | nil => exact .nil _
  | edge lt ha ok => exact .edge lt ha ok.1
  | append _ _ p q => exact p.append q

theorem High.path (h : High Q m n u) : Path (2*Q) m n u := by
  induction h with
  | nil => exact .nil _
  | edge lt hb => exact .edge (by omega) hb (.inr (by
      simp only [delta,decide_eq_false_iff_not]; omega))
  | append _ _ p q => exact p.append q

private theorem commutes (lt : x<Q) (ev : Q%2=0) (ha : a<2)
    (mid : nextLow (2*Q) m b=x+Q*a) :
    (pair (2*Q) m b<Q ↔ permit Q x a) ∧
    (pair (2*Q) m b<Q → pair (2*Q) m b=nextLow Q x a) ∧
    weight m (nextLow (2*Q) m b) + parity (nextLow Q x a) =
      weight x (nextLow Q x a) + parity m := by
  have t := modstep lt ev ha
  have eq : pair (2*Q) m b=project (2*Q) (x+Q*a) := by
    rw [pair,mid,nextLow,Nat.mul_zero,Nat.add_zero]; rfl
  rw [eq,mid]
  refine ⟨t.1,fun h => (Nat.mod_eq_of_lt h).symm.trans t.2,?_⟩
  have p : (x+Q*a)%2=x%2 := by
    rw [Nat.add_mod,Nat.mul_mod,ev,Nat.zero_mul]; simp
  unfold weight parity
  rw [p]; omega

private theorem after (Q x a : Nat) : project Q (nextLow Q x a) = pair Q x a := by
  simp only [pair,nextLow,project,Nat.mul_zero,Nat.add_zero]

theorem down (ev : Q%2=0) (h : High Q m n u) :
    Low Q (project Q m) (project Q n) (u + parity n - parity m) := by
  induction h with
  | @nil m lt =>
    rw [show 0+parity m-parity m=0 by omega]
    exact .nil (Nat.mod_lt _ (by omega))
  | @edge m b lt hb keep =>
    obtain ⟨a,ha,eq⟩ := unshift lt b
    have t : project Q m<Q := Nat.mod_lt _ (by omega)
    obtain ⟨ok,e,w⟩ := commutes t ev ha eq
    rw [e keep,after,show weight m (nextLow (2*Q) m b) + parity (nextLow Q (project Q m) a)
        - parity m=weight (project Q m) (nextLow Q (project Q m) a) by omega]
    exact .edge t ha (ok.mp keep)
  | @append x y z u v _ _ p q =>
    rw [show u+v+parity z-parity x=(u+parity y-parity x)+(v+parity z-parity y) by omega]
    exact p.append q

theorem up (ev : Q%2=0) (h : Low Q x y u) (lm : m<Q) (start : project Q m=x) :
    ∃ n, n<Q ∧ project Q n=y ∧ High Q m n (u+parity m-parity n) := by
  induction h generalizing m with
  | nil =>
    exact ⟨m,lm,start,by rw [show 0+parity m-parity m=0 by omega]; exact .nil lm⟩
  | @edge x a lt ha ok =>
    obtain ⟨b,hb,eq⟩ := shift lm ha
    rw [start] at eq
    obtain ⟨cond,e,w⟩ := commutes lt ev ha eq
    have keep := cond.mpr ok
    refine ⟨_,keep,by rw [e keep,after],?_⟩
    rw [show weight x (nextLow Q x a)+parity m-parity (pair (2*Q) m b) =
      weight m (nextLow (2*Q) m b) by rw [e keep]; omega]
    exact .edge lm hb keep
  | @append x y z u v _ _ p q =>
    obtain ⟨j,lj,ej,f⟩ := p lm start
    obtain ⟨n,ln,en,g⟩ := q lj ej
    refine ⟨n,ln,en,?_⟩
    rw [show u+v+parity m-parity n=(u+parity m-parity j)+(v+parity j-parity n) by omega]
    exact f.append g

theorem reflects_zero (mod3 : Q%3=1) (lm : m<Q) (e : project Q m=0) : m=0 :=
  SmallMachinePhase.barrier mod3 ⟨lm,by omega,by simpa [project] using e⟩

theorem at_zero (Q : Nat) : project Q 0=0 := by simp [project,rule]

/-- The shift in weight on returning to zero is the parity of the
starting point at the larger width. -/
theorem home_iff (ev : Q%2=0) (mod3 : Q%3=1) (lm : m<Q) :
    Low Q (project Q m) 0 u ↔ High Q m 0 (u+parity m) := by
  constructor
  · intro h
    obtain ⟨n,ln,e,p⟩ := up ev h lm rfl
    have h0 := reflects_zero mod3 ln e
    subst n
    simpa [parity] using p
  · intro h
    have p := down ev h
    rw [at_zero,show u+parity m+parity 0-parity m=u by unfold parity; omega] at p
    exact p

theorem returns (ev : Q%2=0) (mod3 : Q%3=1) :
    Low Q 0 0 u ↔ High Q 0 0 u := by
  simpa [parity,at_zero] using home_iff (u:=u) (m:=0) ev mod3 (by omega)

theorem both (ev : Q%2=0) (mod3 : Q%3=1) (p : Low Q 0 0 u) :
    Path Q 0 0 u ∧ Path (2*Q) 0 0 u := ⟨p.path,((returns ev mod3).mp p).path⟩

theorem fixed (ev : Q%2=0) (mod3 : Q%3=1) (size : 2<Q) :
    Low Q 2 0 u ↔ High Q 1 0 (u+1) := by
  have h : project Q 1=2 := by rw [project,show rule false 1=2 from shortcut 0,Nat.mod_eq_of_lt size]
  simpa only [h,show parity 1=1 by decide] using
    home_iff (u:=u) (m:=1) ev mod3 (by omega)

/-- The extra guard is consequential. The row 1 at the lower
width can only stay at 1 when Q is larger than four. -/
theorem trapped (size : 4<Q) (h : Low Q x y u) (one : x=1) : y=1 ∧ u=0 := by
  induction h with
  | nil => exact ⟨one,rfl⟩
  | @edge x a lt ha ok =>
    subst x
    have e : a=0 := by
      have := ok.2
      omega
    subst a
    have s : nextLow Q 1 0=2 := by
      rw [nextLow,Nat.mul_zero,Nat.add_zero,show rule false 1=2 from shortcut 0,Nat.mod_eq_of_lt (by omega)]
    rw [pair,s,nextLow,Nat.mul_zero,Nat.add_zero,show rule false 2=1 by decide,Nat.mod_eq_of_lt (by omega)]
    decide
  | append _ _ p q =>
    have l := p one
    have r := q l.1
    exact ⟨r.1,by omega⟩

end SmallMachineShared
