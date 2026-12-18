import SmallMachineReturns

/-!
# A uniform launch from residue 1

At odd width 2r+1, the control word 1 followed by r-1 zeros has
r pairs of parity 10. The resulting residue is 1 + 2·3^(r-1).
A second construction starts at 34 + 2·4^h and reaches 1 + 2·3^(h-2)
at any sufficiently large modulus.
-/

namespace SmallMachineLaunch
open SmallMachinePairCarry SmallMachineFiveArithmetic SmallMachineReturns

theorem coast {Q b : Nat} (n : Nat) (lt : 2*(1+2*4^n*b) < Q) :
    Path Q (1+2*4^n*b) (1+2*3^n*b) 0 := by
  induction n generalizing b with
  | zero => exact Path.nil _
  | succ n ih =>
    let c := 4^n*b
    rw [Nat.pow_succ,Nat.pow_succ,
      show 2*(4^n*4)*b=8*c by dsimp [c]; grind,
      show 2*(3^n*3)*b=2*3^n*(3*b) by grind]
    rw [Nat.pow_succ,show 2*(4^n*4)*b=8*c by dsimp [c]; grind] at lt
    have pair : Path Q (1+8*c) (1+6*c) 0 := by
      apply edge (a:=0) (m:=2+12*c) (by omega) (by decide)
      · right; simp [delta]; omega
      · have h := shortcut (4*c)
        rw [show 2*(4*c)+1=1+8*c by omega] at h
        rw [nextLow,h,Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [nextLow,rule,if_pos (by omega),Nat.mul_zero,Nat.add_zero,
          Nat.mod_eq_of_lt (by omega)]
        omega
      · unfold weight; omega
    rw [show 6*c=2*4^n*(3*b) by dsimp [c]; grind] at pair
    exact pair.append (ih (b:=3*b) (by
      rw [show 2*4^n*(3*b)=6*c by dsimp [c]; grind]; omega))

theorem launch {r : Nat} (hr : 2 ≤ r) :
    Path (2*4^r) 1 (1+2*3^(r-1)) 0 := by
  have lt : 0 < 4^(r-1) := Nat.pow_pos (by decide)
  have shape : 2*4^r = 8*4^(r-1) := by
    have h := Nat.pow_succ 4 (r-1)
    rw [show (r-1).succ=r by omega] at h
    omega
  have first : Path (2*4^r) 1 (1+2*4^(r-1)) 0 := by
    apply edge (a:=1) (m:=2+4*4^(r-1)) (by omega) (by decide) (Or.inl (by decide))
    · rw [nextLow,show rule false 1=2 from shortcut 0,Nat.mul_one,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [nextLow,rule,if_pos (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    · unfold weight; omega
  have rest := coast (Q:=2*4^r) (b:=1) (r-1) (by omega)
  simp only [Nat.mul_one] at rest
  exact first.append rest

theorem from_zero {r : Nat} (hr : 2 ≤ r) :
    ∃ w < (0 : Int), Path (2*4^r) 0 (1+2*3^(r-1)) w := by
  obtain ⟨w,neg,h⟩ := exit_zero (k:=2*r+1) (by omega)
  rw [Nat.pow_succ',Nat.pow_mul] at h
  exact ⟨w,neg,by simpa using h.append (launch hr)⟩

private theorem unwrapped {Q x y : Nat} (bound : y<Q)
    (step : 2*y=if x%2=0 then x else 3*x+1) : nextLow Q x 0=y := by
  have e : rule false x=y := by
    split at step
    · rw [rule,if_pos (by omega)]; omega
    · have h := shortcut (x/2)
      rw [show 2*(x/2)+1=x by omega] at h
      omega
  rw [nextLow,e,Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt bound]

private theorem plain {Q x m y : Nat} {w : Int}
    (small : 2*x<Q) (mid : m<Q) (last : y<Q)
    (a : 2*m=if x%2=0 then x else 3*x+1)
    (b : 2*y=if m%2=0 then m else 3*m+1)
    (hw : weight x m=w) : Path Q x y w :=
  edge (a:=0) (by omega) (by decide) (Or.inr (by simp [delta]; omega))
    (unwrapped mid a) (unwrapped last b) hw

/-- The first five pairs follow 34 → 26 → 20 → 5 → 4 → 1 in the low
part. The added bit acquires a factor of 27 from the three odd ticks.
All h controls are zero. -/
theorem raised {h Q : Nat} (hh : 5 ≤ h) (large : 8*4^h ≤ Q) :
    Path Q (34+2*4^h) (1+2*3^(h-2)) (-2) := by
  let b := 4^(h-5)
  have pos : 0<b := Nat.pow_pos (by decide)
  have scale : 4^h = 1024*b := by
    change 4^h = 4^5*4^(h-5)
    rw [← Nat.pow_add,show 5+(h-5)=h by omega]
  rw [scale,show 2*(1024*b)=2048*b by omega]
  rw [scale] at large
  have a : Path Q (34+2048*b) (26+1536*b) 0 := by
    apply plain (m:=17+1024*b) (by omega) (by omega) (by omega)
      (by split <;> omega) (by split <;> omega) (by unfold weight; omega)
  have c : Path Q (26+1536*b) (20+1152*b) 0 := by
    apply plain (m:=13+768*b) (by omega) (by omega) (by omega)
      (by split <;> omega) (by split <;> omega) (by unfold weight; omega)
  have d : Path Q (20+1152*b) (5+288*b) (-1) := by
    apply plain (m:=10+576*b) (by omega) (by omega) (by omega)
      (by split <;> omega) (by split <;> omega) (by unfold weight; omega)
  have e : Path Q (5+288*b) (4+216*b) 0 := by
    apply plain (m:=8+432*b) (by omega) (by omega) (by omega)
      (by split <;> omega) (by split <;> omega) (by unfold weight; omega)
  have f : Path Q (4+216*b) (1+54*b) (-1) := by
    apply plain (m:=2+108*b) (by omega) (by omega) (by omega)
      (by split <;> omega) (by split <;> omega) (by unfold weight; omega)
  have rest := coast (Q:=Q) (b:=27) (h-5) (by change 2*(1+2*b*27)<Q; omega)
  rw [show 2*4^(h-5)*27=54*b by dsimp [b]; omega,
    Nat.mul_assoc, show 3^(h-5)*27 = 3^(h-2) by
      change 3^(h-5)*3^3=3^(h-2)
      rw [← Nat.pow_add, show h-5+3=h-2 by omega]] at rest
  exact ((((a.append c).append d).append e).append f).append rest

end SmallMachineLaunch
