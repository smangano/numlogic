import SmallMachineStream

/-!
# Three free controls at the end of the sparse launch

Take B = 2^(k−5−p) where p is the parity of k. For each of the eight
prefixes a,u,v the first 5+p input parities are fixed, and the next
residue plus one is B times an explicit coefficient. A single wrap
when a=u=1 accounts for the product term in each coefficient.
-/

namespace SmallMachinePrelude
open SmallMachineFiveArithmetic SmallMachinePairCarry

def wire (a u v : Nat) : Nat → Nat
  | 0 => a
  | 2 => u
  | 4 => v
  | _ => 0

def evenCoeff (a u v : Nat) := 3+3*a+4*u+16*v-8*a*u
def oddCoeff (a u v : Nat) := 3+9*a+12*u+16*v-16*a*u

/-- At an even modulus, doubling the output either preserves the
numerator or removes twice the modulus. -/
private theorem advance {Q t z a : Nat} (ev : Q%2=0) (lt : t<Q) (ha : a<2)
    (e : z=nextLow Q t a) :
    z<Q ∧
    (2*z = (if t%2=0 then t else 3*t+1) + Q*a ∨
     2*z+2*Q = (if t%2=0 then t else 3*t+1) + Q*a) := by
  subst z
  have f : 2*rule false t=if t%2=0 then t else 3*t+1 := by
    split
    · rw [rule,if_pos (by omega)]; omega
    · have h := shortcut (t/2)
      rw [show 2*(t/2)+1=t by omega] at h
      omega
  have g : 2*(Q/2*a)=Q*a := by rw [← Nat.mul_assoc,show 2*(Q/2)=Q by omega]
  have small : Q*a≤Q := by simpa using Nat.mul_le_mul_left Q (show a≤1 by omega)
  rw [nextLow,← f]
  refine ⟨Nat.mod_lt _ (by omega),?_⟩
  by_cases h : rule false t + Q/2*a<Q
  · rw [Nat.mod_eq_of_lt h]; left; omega
  · have lt' : rule false t + Q/2*a-Q<Q := by split at f <;> omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt lt']; right; omega

variable {B a u v : Nat} {x : Nat → Nat}

/-- For even k the prefix is 10100. All three entrances are free. -/
theorem even_prelude (pos : 0<B) (start : 3*x 0+13=32*B)
    (ha : a<2) (hu : u<2) (hv : v<2)
    (step : ∀ i, i<5 → x (i+1)=nextLow (32*B) (x i) (wire a u v i)) :
    delta (32*B) (x 0)=false ∧ delta (32*B) (x 2)=false ∧
    delta (32*B) (x 4)=false ∧
    x 0%2=1 ∧ x 1%2=0 ∧ x 2%2=1 ∧ x 3%2=0 ∧ x 4%2=0 ∧
    x 5+1=evenCoeff a u v*B := by
  have ev : (32*B)%2=0 := by omega
  have la : B*a≤B := by simpa using Nat.mul_le_mul_left B (show a≤1 by omega)
  have lu : B*u≤B := by simpa using Nat.mul_le_mul_left B (show u≤1 by omega)
  have lv : B*v≤B := by simpa using Nat.mul_le_mul_left B (show v≤1 by omega)
  obtain ⟨l1,e1⟩ := advance ev (by omega : x 0<32*B) ha (step 0 (by decide))
  obtain ⟨l2,e2⟩ := advance ev l1 (by decide : 0<2) (step 1 (by decide))
  obtain ⟨l3,e3⟩ := advance ev l2 hu (step 2 (by decide))
  obtain ⟨l4,e4⟩ := advance ev l3 (by decide : 0<2) (step 3 (by decide))
  obtain ⟨_,e5⟩ := advance ev l4 hv (step 4 (by decide))
  simp only [Nat.reduceAdd,Nat.mul_zero,Nat.add_zero,Nat.mul_assoc] at l1 l2 l3 l4 e1 e2 e3 e4 e5
  have p0 : x 0%2=1 := by omega
  rw [if_neg (by omega)] at e1
  replace e1 : x 1+6=16*B+16*(B*a) := by omega
  have p1 : x 1%2=0 := by omega
  rw [if_pos p1] at e2
  replace e2 : x 2+3=8*B+8*(B*a) := by omega
  have p2 : x 2%2=1 := by omega
  rw [if_neg (by omega)] at e3
  replace e3 : x 3+4+32*(B*(a*u))=12*B+12*(B*a)+16*(B*u) := by
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
      rcases (show u=0 ∨ u=1 by omega) with rfl|rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one] at e2 e3 ⊢ <;> omega
  have p3 : x 3%2=0 := by omega
  rw [if_pos p3] at e4
  replace e4 : 2*x 4=x 3 := by omega
  have p4 : x 4%2=0 := by omega
  rw [if_pos p4] at e5
  replace e5 : 2*x 5=x 4+32*(B*v) := by omega
  refine ⟨?_,?_,?_,p0,p1,p2,p3,p4,?_⟩
  · simp [delta]; omega
  · simp [delta]; omega
  · simp [delta,p4]
  rw [evenCoeff,Nat.sub_mul,show (3+3*a+4*u+16*v)*B=3*B+3*(B*a)+4*(B*u)+16*(B*v) by grind,
      show 8*a*u*B=8*(B*(a*u)) by grind]
  omega


/-- For odd k the prefix is 010100. All three entrances are free. -/
theorem odd_prelude (pos : 0<B) (start : 3*x 0+26=64*B)
    (ha : a<2) (hu : u<2) (hv : v<2)
    (step : ∀ i, i<6 → x (i+1)=nextLow (64*B) (x i) (wire a u v i)) :
    delta (64*B) (x 0)=false ∧ delta (64*B) (x 2)=false ∧
    delta (64*B) (x 4)=false ∧
    x 0%2=0 ∧ x 1%2=1 ∧ x 2%2=0 ∧ x 3%2=1 ∧ x 4%2=0 ∧ x 5%2=0 ∧
    x 6+1=oddCoeff a u v*B := by
  have ev : (64*B)%2=0 := by omega
  have la : B*a≤B := by simpa using Nat.mul_le_mul_left B (show a≤1 by omega)
  have lu : B*u≤B := by simpa using Nat.mul_le_mul_left B (show u≤1 by omega)
  have lv : B*v≤B := by simpa using Nat.mul_le_mul_left B (show v≤1 by omega)
  obtain ⟨l1,e1⟩ := advance ev (by omega : x 0<64*B) ha (step 0 (by decide))
  obtain ⟨l2,e2⟩ := advance ev l1 (by decide : 0<2) (step 1 (by decide))
  obtain ⟨l3,e3⟩ := advance ev l2 hu (step 2 (by decide))
  obtain ⟨l4,e4⟩ := advance ev l3 (by decide : 0<2) (step 3 (by decide))
  obtain ⟨l5,e5⟩ := advance ev l4 hv (step 4 (by decide))
  obtain ⟨_,e6⟩ := advance ev l5 (by decide : 0<2) (step 5 (by decide))
  simp only [Nat.reduceAdd,Nat.mul_zero,Nat.add_zero,Nat.mul_assoc]
    at l1 l2 l3 l4 l5 e1 e2 e3 e4 e5 e6
  have p0 : x 0%2=0 := by omega
  rw [if_pos p0] at e1
  replace e1 : 2*x 1=x 0+64*(B*a) := by omega
  have p1 : x 1%2=1 := by omega
  rw [if_neg (by omega)] at e2
  replace e2 : x 2+6=16*B+48*(B*a) := by omega
  have p2 : x 2%2=0 := by omega
  rw [if_pos p2] at e3
  replace e3 : x 3+3=8*B+24*(B*a)+32*(B*u) := by omega
  have p3 : x 3%2=1 := by omega
  rw [if_neg (by omega)] at e4
  replace e4 : x 4+4+64*(B*(a*u))=12*B+36*(B*a)+48*(B*u) := by
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
      rcases (show u=0 ∨ u=1 by omega) with rfl|rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one] at e3 e4 ⊢ <;> omega
  have p4 : x 4%2=0 := by omega
  rw [if_pos p4] at e5
  replace e5 : 2*x 5=x 4+64*(B*v) := by omega
  have p5 : x 5%2=0 := by omega
  rw [if_pos p5] at e6
  replace e6 : 2*x 6=x 5 := by omega
  refine ⟨?_,?_,?_,p0,p1,p2,p3,p4,p5,?_⟩
  · simp [delta,p0]
  · simp [delta,p2]
  · simp [delta,p4]
  rw [oddCoeff,Nat.sub_mul,show (3+9*a+12*u+16*v)*B=3*B+9*(B*a)+12*(B*u)+16*(B*v) by grind,
      show 16*a*u*B=16*(B*(a*u)) by grind]
  omega

end SmallMachinePrelude
