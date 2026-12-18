import SmallMachineTail

/-!
# Certifying a loop simultaneously at infinitely many widths

A row b+s·n represents an input for every modulus Q=q+d·n.
We check a doubled step separately for its constant and linear
coefficients. The guards and ranges are linear inequalities.
-/

namespace SmallMachineLoopCheck
open SmallMachinePairCarry SmallMachineFiveArithmetic SmallMachineTail

structure Line where
  b : Nat
  s : Nat
deriving DecidableEq, Repr

def val (x : Line) (n : Nat) := x.b+x.s*n

def inside (x q : Line) : Bool := decide (x.b<q.b ∧ x.s≤q.s ∧ x.s%2=0)

theorem small {x q : Line} (h : inside x q=true) (n : Nat) :
    val x n<val q n ∧ val x n%2=x.b%2 := by
  simp only [inside,decide_eq_true_eq] at h
  have := Nat.mul_le_mul_right n h.2.1
  unfold val
  refine ⟨by omega,?_⟩
  rw [Nat.add_mod,Nat.mul_mod,h.2.2,Nat.zero_mul,Nat.add_zero,Nat.mod_mod]

/-- Doubled transition before reducing modulo Q. -/
def raw (q x : Line) (a : Nat) : Line :=
  ⟨(1+2*(x.b%2))*x.b+x.b%2+q.b*a, (1+2*(x.b%2))*x.s+q.s*a⟩

def wraps (q x : Line) (a : Nat) := (raw q x a).b/(2*q.b)

def advance (q x : Line) (a : Nat) : Line :=
  let t := raw q x a
  let w := wraps q x a
  ⟨(t.b-2*q.b*w)/2, (t.s-2*q.s*w)/2⟩

def tick (q x : Line) (a : Nat) : Bool :=
  let t := raw q x a
  let w := wraps q x a
  let y := advance q x a
  inside x q && inside y q &&
    decide (t.b=2*y.b+2*q.b*w ∧ t.s=2*y.s+2*q.s*w)

private theorem double (x : Nat) :
    2*rule false x=(1+2*(x%2))*x+x%2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · rw [rule,if_pos h,h]; omega
  · have e := shortcut (x/2)
    rw [show 2*(x/2)+1=x by omega] at e
    rw [h,e]; omega

variable {q x : Line} {a : Nat}

theorem actual (even : q.b%2=0 ∧ q.s%2=0) (h : tick q x a=true) (n : Nat) :
    nextLow (val q n) (val x n) a=val (advance q x a) n := by
  simp only [tick,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,par⟩ := small h.1.1 n
  have lt := (small h.1.2 n).1
  have ev : 2*(val q n/2)=val q n := by
    have e : val q n%2=0 := by
      rw [val,Nat.add_mod,Nat.mul_mod,even.1,even.2]; simp
    omega
  have d : 2*(rule false (val x n)+val q n/2*a)=val (raw q x a) n := by
    rw [Nat.mul_add,double,par,← Nat.mul_assoc 2 (val q n/2),ev]
    simp only [raw,val]
    grind
  have eq : rule false (val x n)+val q n/2*a =
      val (advance q x a) n + val q n*wraps q x a := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    rw [d,val,h.2.1,h.2.2]
    unfold val
    grind
  rw [nextLow,eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]

def allowed (q x : Line) (a : Nat) : Bool :=
  decide (a<2 ∧ (a≠0 ∨ x.b%2=0 ∨ (3*x.b+1<2*q.b ∧ 3*x.s≤2*q.s)))

theorem legal (ok : allowed q x a=true) (bound : inside x q=true) (n : Nat) :
    a<2 ∧ (a≠0 ∨ delta (val q n) (val x n)=false) := by
  simp only [allowed,decide_eq_true_eq] at ok
  refine ⟨ok.1,?_⟩
  rcases ok.2 with h|h|h
  · exact Or.inl h
  · right; simp [delta,(small bound n).2,h]
  · right
    have b := Nat.mul_le_mul_right n h.2
    rw [Nat.mul_assoc,Nat.mul_assoc] at b
    simp only [delta,val,decide_eq_false_iff_not]
    omega

def run (q target : Line) : List Nat → Line → Nat → Bool
  | [], x, need => decide (x=target ∧ need=0)
  | a::rest, x, need =>
    let m := advance q x a
    let y := advance q m 0
    allowed q x a && tick q x a && tick q m 0 &&
      run q target rest y (need-(x.b%2+m.b%2))

theorem sound {target : Line} {w : List Nat} {need : Nat}
    (even : q.b%2=0 ∧ q.s%2=0) (h : run q target w x need=true) (n : Nat) :
    ∃ u, need≤u ∧ Walk (val q n) (val x n) (val target n) w.length u := by
  induction w generalizing x need with
  | nil =>
    simp only [run,decide_eq_true_eq] at h
    rw [h.1,h.2]; exact ⟨0,by decide,.nil _⟩
  | cons a rest ih =>
    simp only [run,Bool.and_eq_true] at h
    obtain ⟨⟨⟨ok,e₁⟩,e₂⟩,more⟩ := h
    obtain ⟨u,b,walk⟩ := ih more
    have inside₁ : inside x q=true := by simp only [tick,Bool.and_eq_true] at e₁; exact e₁.1.1
    have inside₂ : inside (advance q x a) q=true := by
      simp only [tick,Bool.and_eq_true] at e₁; exact e₁.1.2
    obtain ⟨la,g⟩ := legal ok inside₁ n
    obtain ⟨lt,p⟩ := small inside₁ n
    have s := (small inside₂ n).2
    rw [← actual even e₂ n,← actual even e₁ n] at walk
    exact ⟨_, by rw [p,actual even e₁ n,s]; omega, .cons lt la g walk⟩

/-- A positive loop with a bound independent of the switch width. -/
def Short (Q : Nat) : Prop :=
  ∃ z l u, z<Q ∧ l≤9 ∧ l<u ∧ (Q=64 ∨ 4*l≤3*u) ∧ Walk Q z z l u

/-- Width six has a separate constant certificate. In every other case
at least two thirds of the individual ticks must be odd. -/
def quota (q : Line) (l : Nat) :=
  if q.b=64 ∧ q.s=0 then l+1 else max (l+1) ((4*l+2)/3)

def good (q x : Line) (w : List Nat) :=
  decide (q.b%2=0 ∧ q.s%2=0 ∧ w.length≤9) &&
  inside x q && run q x w x (quota q w.length)

theorem short {w : List Nat} (h : good q x w=true) (n : Nat) :
    Short (val q n) := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨e,f,b⟩,inQ⟩,r⟩ := h
  obtain ⟨u,lt,path⟩ := sound ⟨e,f⟩ r n
  refine ⟨_,_,_,(small inQ n).1,b,?_,?_,path⟩
  · unfold quota at lt
    split at lt <;> omega
  · unfold quota at lt
    split at lt
    · rename_i h
      simp [val,h.1,h.2]
    · right; omega

structure Spec where
  period : Nat
  slot : Nat
  divisor : Nat
  base : Nat
  start : Line
  word : List Nat
deriving Repr

/-- slot is the residue of k−1. The period applies to powers of two
modulo the odd divisor. The graph moduli then agree modulo twice it. -/
def valid (s : Spec) :=
  decide (0<s.period ∧ 360%s.period=0 ∧ 0<s.divisor ∧
    2^s.period%s.divisor=1 ∧ s.base≤2^27 ∧
    s.base%(2*s.divisor)=(2^(s.slot+1))%(2*s.divisor)) &&
  good ⟨s.base,2*s.divisor⟩ s.start s.word

theorem lift {k : Nat} {s : Spec} (large : 27≤k) (ok : valid s=true)
    (slot : (k-1)%360%s.period=s.slot) : Short (2^k) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hp,div,hD,period,base,hb⟩,test⟩ := ok
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero div)] at slot
  have remainder : 2^(k-1)%s.divisor=2^s.slot%s.divisor := by
    have e := Nat.mod_add_div (k-1) s.period
    rw [slot] at e
    rw [← e,Nat.pow_add,Nat.pow_mul 2 s.period,Nat.mul_mod,
        Nat.pow_mod (2^s.period),period,Nat.one_pow,← Nat.mul_mod,Nat.mul_one]
  have congr : 2^k%(2*s.divisor)=s.base%(2*s.divisor) := by
    rw [hb,show k=(k-1)+1 by omega,Nat.pow_succ',Nat.pow_succ' (n:=s.slot),
        Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,remainder]
  have le := Nat.le_trans base (Nat.pow_le_pow_right (by decide : 0<2) large)
  let n := (2^k-s.base)/(2*s.divisor)
  have eq : val ⟨s.base,2*s.divisor⟩ n=2^k := by
    have h : 2*s.divisor ∣ 2^k-s.base := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.sub_mod_eq_zero_of_mod_eq congr]
    simp only [val,n,Nat.mul_div_cancel' h,Nat.add_sub_of_le le]
  rw [← eq]
  exact short test n

theorem positive {Q : Nat} (h : Short Q) :
    ∃ z w, z<Q ∧ 0<w ∧ SmallMachineReturns.Path Q z z w := by
  obtain ⟨z,l,u,lt,_,p,_,h⟩ := h
  exact ⟨z,_,lt,by omega,h.path⟩

end SmallMachineLoopCheck
