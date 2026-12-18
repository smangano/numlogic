import SmallMachineOddBudget
import SmallMachineDecode

/-!
# A sliding window shorter than the modulus width

Use a lookahead of m ticks and modulus C * 2^m, where C is 4 or 2
for even or odd encounter widths. The entire moving calculation uses
C, not the unknown width. Corrections are written on opposite sides
of the equalities to avoid truncated subtraction.
-/
namespace SmallMachineLookahead
open SmallMachineFiveArithmetic SmallMachineProgram SmallMachineDelayed
open SmallMachinePairCarry SmallMachineSpacing SmallMachineSingle SmallMachineOddBudget

variable {k x C t : Nat}

theorem observation (k m : Nat) :
    bit (nextLow (2^(k+1)) m 0) k = finish m (k+1)%2 := by
  have h := SmallMachineDecode.last (k:=k+1) (by omega) m 0
  simpa [SmallMachineReserve.delayedBit,(last m (k+1)).2.2] using h

/-- Move the observation window forward by one tick with an arbitrary
integer ratio C between the modulus and the observation length's power
of two. The new letter is computed before the final shortcut. -/
theorem advance (C t x a : Nat) :
    let Q := C*2^(t+1)
    let y := nextLow Q x a
    let c := (rule false x + Q/2*a)/Q
    let s := ones x (t+1)
    let v := finish y t
    v + 3^(s-x%2)*(C*(2*c)) = finish x (t+1) + 3^(s-x%2)*(C*a) ∧
    finish y (t+1) = rule false v ∧ ones y (t+1) = s-x%2+v%2 := by
  dsimp only
  let Q := C*2^(t+1)
  let y := nextLow Q x a
  let c := (rule false x + Q/2*a)/Q
  have d : Q=2^t*(C*2) := by unfold Q; rw [Nat.pow_succ]; grind
  have e : Q/2=2^t*C := by rw [d,← Nat.mul_assoc,Nat.mul_div_cancel _ (by decide)]
  have f : y+2^t*(C*(2*c))=rule false x+2^t*(C*a) := by
    rw [← Nat.mul_assoc C 2,← Nat.mul_assoc,← d,← Nat.mul_assoc,← e]
    exact Nat.mod_add_div _ _
  obtain ⟨j,l⟩ := transport y (C*(2*c)) t
  obtain ⟨g,r⟩ := transport (rule false x) (C*a) t
  rw [f,g] at j
  rw [f,r,← j] at l
  rw [finish,ones,Nat.add_sub_cancel_left]
  exact ⟨l.symm,(last y t).1,by rw [(last y t).2.1,← j]⟩

theorem shift (C t x a : Nat) :
    let Q := C*2^(t+2)
    let m := nextLow Q x a
    let y := nextLow Q m 0
    let c := (rule false x + Q/2*a)/Q
    let w := (rule false m + Q/2*0)/Q
    let h := finish x (t+2)
    let s := ones x (t+2)
    let v := finish m (t+1)
    let u := rule false v
    let s' := s-x%2+v%2-m%2+u%2
    v + 3^(s-x%2)*(C*(2*c)) = h + 3^(s-x%2)*(C*a) ∧
    finish y (t+2) + C*3^s'*w = rule false u ∧
    ones y (t+2)=s' ∧ bit y t=v%2 ∧ bit y (t+1)=u%2 := by
  intro Q m y c w h s v u s'
  have z : v + 3^(s-x%2)*(C*(2*c)) = h + 3^(s-x%2)*(C*a) ∧
      finish m (t+2) = u ∧ ones m (t+2) = s-x%2+v%2 := advance C (t+1) x a
  have g : finish y (t+1) + 3^(ones m (t+2)-m%2)*(C*(2*w)) = finish m (t+2) := by
    have p := (advance C (t+1) m 0).1
    simpa only [Nat.mul_zero,Nat.add_zero] using p
  have r := transport (finish y (t+1)) (3^(ones m (t+2)-m%2)*C*w) 1
  have j : finish y (t+1) + 2^1*(3^(ones m (t+2)-m%2)*C*w) = u := by
    rw [← z.2.1,← g]; grind
  have f := r.1
  have d := r.2
  rw [j] at f d
  change u%2+0=finish y (t+1)%2+0 at f
  change rule false u=rule false (finish y (t+1))+
      3^(finish y (t+1)%2+0)*(3^(ones m (t+2)-m%2)*C*w) at d
  simp only [Nat.add_zero] at f d
  have j' : bit y (t+1)=u%2 := ((last y _).2.2).trans f.symm
  have s0 := (advance C (t+1) m 0).2.2
  have a' : ones y (t+2)=s' := by
    change ones y (t+2)=ones m (t+2)-m%2+finish y (t+1)%2 at s0
    rw [s0,z.2.2,← f]
  refine ⟨z.1,?_,a',?_,j'⟩
  · rw [(last y _).1, d]
    unfold s'
    rw [Nat.pow_add,z.2.2,← f]
    grind
  · have l : y + 2^(t+1)*(2*C*w) = rule false m := by
      have a0 := Nat.mod_add_div (rule false m + Q/2*0) Q
      change y+Q*w=rule false m+Q/2*0 at a0
      rw [Nat.mul_zero,Nat.add_zero] at a0
      rw [← a0]
      unfold Q
      rw [Nat.pow_succ 2 (t+1)]
      grind
    have e := (last y t).2.2
    have q := (transport y (2*(2*C*w)) t).2
    change bit y t=finish (rule false m) t%2
    rw [← l, Nat.pow_succ, Nat.mul_assoc,q,e]
    rw [← Nat.mul_assoc (3^_) 2, Nat.mul_comm (3^_) 2, Nat.mul_assoc]
    omega

/-- At a B start the window cost is the actual odd-tick count incurred
if B is taken. It is defined even when the chosen continuation is A. -/
theorem cost (hk : 5≤k) (x : Nat) : paid k x true =
    ones x (k-2+k%2) := by
  rw [paid,exactCharge hk (by simp [L]; omega)]
  congr 1
  simp [L]; omega

theorem window (hk : 5≤k) : (if k%2=0 then 4 else 2)*2^(k-2+k%2)=2^k := by
  rcases Nat.mod_two_eq_zero_or_one k with h|h
  · rw [if_pos h,h,Nat.add_zero,show 4=2^2 by rfl,← Nat.pow_add,show 2+(k-2)=k by omega]
  · rw [if_neg (by omega),h,show 2*2^(k-2+1)=2^(k-2+1+1) from Nat.pow_succ'.symm,
      show k-2+1+1=k by omega]

end SmallMachineLookahead
