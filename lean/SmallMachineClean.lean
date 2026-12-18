import SmallMachineSpacing
import SmallMachineBranch

/-!
# Comparing two arms through a clean pair

At odd width use twice the pair input. At even width use the middle
residue and continue to the next middle. Both normalizations put the
two arms on the same interval with a single threshold for each arm.
-/

namespace SmallMachineClean
open SmallMachineSpacing SmallMachinePairCarry SmallMachineFiveArithmetic

open SmallMachineBranch

private def Arm (Q b x y : Nat) : Prop :=
  ∃ c : Int, 4*(y:Int)=3*(x:Int)+(b:Int)+2*(Q:Int)*c ∧
    (-1≤c ∧ c≤1) ∧ (0<c → 3*x+b<2*Q) ∧ (c<0 → 2*Q≤3*x+b)

variable {Q b x y a d m n : Nat}

private theorem compareArms {u v : Nat} (hb : b≤2) (hx : x<Q) (hy : y<Q)
    (A : Arm Q b x u) (B : Arm Q b y v) :
    Step Q ((x:Int)-y) ((u:Int)-v) := by
  obtain ⟨a,ea,la,pa,na⟩ := A
  obtain ⟨d,ed,ld,pd,nd⟩ := B
  refine ⟨a-d,?_,?_⟩
  · rw [Int.mul_sub (2*(Q:Int))]
    omega
  · omega

private theorem oddTick (p : x%2=1) : rule false x = (3*x+1)/2 := by
  have h := shortcut (x/2)
  rw [show 2*(x/2)+1=x by omega] at h
  omega

private theorem secondHalf (lt : m<Q) (q : m%2=0) :
    nextLow Q m 0 = m/2 := by
  simp only [nextLow,Nat.mul_zero,Nat.add_zero,rule,if_pos q]
  exact Nat.mod_eq_of_lt (by omega)

private theorem oddArm (even : Q%2=0) (lt : x<Q/2) (p : x%2=1)
    (q : nextLow Q x a%2=0) (ha : a<2) :
    Arm Q 2 (2*x) (2*pair Q x a) := by
  have hm : nextLow Q x a < Q := Nat.mod_lt _ (by omega)
  rw [pair,secondHalf hm q]
  unfold nextLow at *
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
  · refine ⟨0,?_⟩
    simp only [oddTick p,Nat.mul_zero,Nat.add_zero,Int.mul_zero] at *
    rw [Nat.mod_eq_of_lt (show (3*x+1)/2<Q by omega)] at q ⊢
    omega
  simp only [oddTick p,Nat.mul_one] at *
  by_cases lo : 3*x+1<Q
  · refine ⟨1,?_⟩
    rw [Nat.mod_eq_of_lt (show (3*x+1)/2+Q/2<Q by omega)] at q ⊢
    rw [Int.mul_one]
    omega
  refine ⟨-1,?_⟩
  rw [Nat.mod_eq_sub_mod (show (3*x+1)/2+Q/2≥Q by omega),
    Nat.mod_eq_of_lt (show (3*x+1)/2+Q/2-Q<Q by omega)] at q ⊢
  rw [Int.mul_neg,Int.mul_one]
  omega

/-- At odd width an even middle puts the next start in the lower half. -/
theorem lowerHalf (even : Q%2=0) (lt : m<Q) (q : m%2=0) :
    nextLow Q m 0<Q/2 := by
  rw [secondHalf lt q]
  omega

/-- Clean odd-width pairs have input parities 10. -/
theorem oddStep (even : Q%2=0) (hx : x<Q/2) (hy : y<Q/2)
    (px : x%2=1) (py : y%2=1)
    (qx : nextLow Q x a%2=0) (qy : nextLow Q y d%2=0)
    (ha : a<2) (hd : d<2) :
    Step Q (2*((x:Int)-y)) (2*((pair Q x a:Int)-pair Q y d)) := by
  have e := compareArms (by decide) (by omega) (by omega)
    (oddArm even hx px qx ha) (oddArm even hy py qy hd)
  simpa only [Int.natCast_mul,Int.mul_sub] using e

/-- From an even input the first tick never wraps. -/
theorem evenMiddle (even : Q%2=0) (lt : x<Q) (p : x%2=0) (ha : a<2) :
    2*nextLow Q x a=x+Q*a := by
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
  · rw [secondHalf lt p,Nat.mul_zero]
    omega
  simp only [nextLow,rule,if_pos p,Nat.mul_one]
  rw [Nat.mod_eq_of_lt (show x/2+Q/2<Q by omega)]
  omega

private theorem evenArm (even : Q%2=0) (lt : m<Q) (q : m%2=1)
    (p : nextLow Q m 0%2=0) (ha : a<2) :
    Arm Q 1 m (nextLow Q (nextLow Q m 0) a) := by
  have lx : nextLow Q m 0 < Q := Nat.mod_lt _ (by omega)
  have e := evenMiddle even lx p ha
  by_cases lo : 3*m+1<2*Q
  · have v : 2*nextLow Q m 0=3*m+1 := by
      simp only [nextLow,oddTick q,Nat.mul_zero,Nat.add_zero]
      rw [Nat.mod_eq_of_lt (show (3*m+1)/2<Q by omega)]
      omega
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
    · refine ⟨0,?_⟩
      rw [Nat.mul_zero] at e
      rw [Int.mul_zero]
      omega
    · refine ⟨1,?_⟩
      rw [Nat.mul_one] at e
      rw [Int.mul_one]
      omega
  have v : 2*nextLow Q m 0+2*Q=3*m+1 := by
    simp only [nextLow,oddTick q,Nat.mul_zero,Nat.add_zero]
    rw [Nat.mod_eq_sub_mod (show (3*m+1)/2≥Q by omega),
      Nat.mod_eq_of_lt (show (3*m+1)/2-Q<Q by omega)]
    omega
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
  · refine ⟨-1,?_⟩
    rw [Nat.mul_zero] at e
    rw [Int.mul_neg,Int.mul_one]
    omega
  · refine ⟨0,?_⟩
    rw [Nat.mul_one] at e
    rw [Int.mul_zero]
    omega

/-- At even width compare odd middles, with even next pair inputs.
The controls a and d belong to the next pair. -/
theorem evenStep (even : Q%2=0) (hm : m<Q) (hn : n<Q)
    (qm : m%2=1) (qn : n%2=1)
    (pm : nextLow Q m 0%2=0) (pn : nextLow Q n 0%2=0)
    (ha : a<2) (hd : d<2) :
    Step Q ((m:Int)-n)
      ((nextLow Q (nextLow Q m 0) a:Int)-nextLow Q (nextLow Q n 0) d) :=
  compareArms (by decide) hm hn (evenArm even hm qm pm ha) (evenArm even hn qn pn hd)

end SmallMachineClean
