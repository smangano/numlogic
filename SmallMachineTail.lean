import SmallMachineZero

/-!
# Affine equation for paths in the two-tick graph

Record the length in pairs and the number of odd ticks separately.
After clearing the divisions by two, the controls disappear modulo Q.
The constant term is at most a third of the multiplier times (4^t - 1).
-/

namespace SmallMachineTail
open SmallMachinePairCarry SmallMachineFiveArithmetic

variable {Q x y t u : Nat}

inductive Walk (Q : Nat) : Nat → Nat → Nat → Nat → Prop
  | nil (x : Nat) : Walk Q x x 0 0
  | cons {x a y t u : Nat} (lt : x < Q) (bit : a < 2)
      (guard : a ≠ 0 ∨ delta Q x = false)
      (rest : Walk Q (nextLow Q (nextLow Q x a) 0) y t u) :
      Walk Q x y (t+1) (x%2 + (nextLow Q x a)%2 + u)

theorem odd_le (walk : Walk Q x y t u) : u ≤ 2*t := by
  induction walk with
  | nil => decide
  | cons _ _ _ _ ih => omega

private theorem tick (even : Q%2=0) (x a : Nat) :
    (2*nextLow Q x a)%Q = (3^(x%2)*x+x%2)%Q := by
  rw [nextLow,Nat.mul_mod_mod,Nat.mul_add,← Nat.mul_assoc 2 (Q/2),
    show 2*(Q/2)=Q by omega,Nat.add_mul_mod_self_left]
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · rw [h,Nat.pow_zero,Nat.one_mul,Nat.add_zero,rule,if_pos h,show 2*(x/2)=x by omega]
  · have e := shortcut (x/2)
    rw [show 2*(x/2)+1=x by omega] at e
    rw [h,Nat.pow_one,e,show 2*(3*(x/2)+2)=3*x+1 by omega]

/-- Add one tick at the start of an affine segment. -/
private theorem prepend {L a : Nat} (even : Q%2=0)
    (tail : ∃ B : Nat, 3*B+3^u ≤ 3^u*L ∧
        (L*y)%Q=(3^u*nextLow Q x a+B)%Q) :
    ∃ B : Nat, 3*B+3^(x%2+u) ≤ 3^(x%2+u)*(2*L) ∧
        (2*L*y)%Q=(3^(x%2+u)*x+B)%Q := by
  obtain ⟨B,bound,eq⟩ := tail
  refine ⟨3^u*(x%2)+2*B,?_,?_⟩
  · rw [Nat.pow_add]
    rcases Nat.mod_two_eq_zero_or_one x with h|h
    · rw [h,Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.mul_left_comm (3^u) 2]
      have := Nat.pow_pos (n:=u) (show 0 < 3 by decide)
      omega
    · rw [h,Nat.pow_one,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm (3^u) 2]
      omega
  · calc
      _ = (2*(3^u*nextLow Q x a+B))%Q := by
        rw [Nat.mul_assoc,← Nat.mul_mod_mod 2,eq,Nat.mul_mod_mod]
      _ = (3^u*(3^(x%2)*x+x%2)+2*B)%Q := by
        rw [Nat.mul_add,Nat.mul_left_comm 2 (3^u),← Nat.mod_add_mod,
          ← Nat.mul_mod_mod (3^u),tick even,Nat.mul_mod_mod,Nat.mod_add_mod]
      _ = _ := by
        rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (3^u),← Nat.pow_add,Nat.add_assoc]

theorem affine (even : Q%2=0) (walk : Walk Q x y t u) :
    ∃ B : Nat, 3*B ≤ 3^u * (4^t - 1) ∧ (4^t*y)%Q=(3^u*x+B)%Q := by
  suffices ∃ B : Nat, 3*B+3^u ≤ 3^u*4^t ∧ (4^t*y)%Q=(3^u*x+B)%Q by
    obtain ⟨B,bound,eq⟩ := this
    exact ⟨B,by rw [Nat.mul_sub,Nat.mul_one]; omega,eq⟩
  induction walk with
  | nil => exact ⟨0,by simp,by simp⟩
  | @cons x a y t u _ _ _ _ ih =>
    rw [Nat.pow_succ',Nat.add_assoc,show 4*4^t=2*(2*4^t) by omega]
    exact prepend even (prepend even ih)

/-! The two counters refine the weight of an ordinary graph path. -/
open SmallMachineReturns

theorem Walk.append {z t' u' : Nat} (a : Walk Q x y t u) (b : Walk Q y z t' u') :
    Walk Q x z (t+t') (u+u') := by
  induction a with
  | nil => simpa using b
  | cons lt bit guard _ ih =>
    rw [Nat.succ_add,Nat.add_assoc]
    exact .cons lt bit guard (ih b)

theorem Walk.path (w : Walk Q x y t u) : Path Q x y ((u : Int)-t) := by
  induction w with
  | nil => simpa using Path.nil _
  | @cons x a y t u lt bit guard _ ih =>
    have cast {i j : Int} (p : Path Q x y i) (e : i=j) : Path Q x y j := e ▸ p
    exact cast ((Path.edge lt bit guard).append ih) (by unfold weight; omega)

theorem of_path {e : Int} (p : Path Q x y e) :
    ∃ t u : Nat, Walk Q x y t u ∧ e=(u : Int)-t := by
  induction p with
  | nil => exact ⟨0,0,.nil _,by simp⟩
  | edge lt bit guard => exact ⟨_,_,.cons lt bit guard (.nil _), by unfold weight; omega⟩
  | append _ _ ih jh =>
    obtain ⟨_,_,a,ea⟩ := ih
    obtain ⟨_,_,b,eb⟩ := jh
    exact ⟨_,_,a.append b, by omega⟩

end SmallMachineTail
