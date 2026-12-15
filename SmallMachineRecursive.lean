import SmallMachineBurst
import SmallMachineApproach

/-!
# Matching the target one bit at a time by changing the width

At width k = 5 + 20s, the launch from 1 ends at X = 1 + 6·59049^s.
To match A = (3·2^k-19)/11 in exactly m+4 low bits, arrange for
5 + 11·59049^s to be divisible by exactly 2^(m+3). One binary
choice in the index s increases this precision by exactly one.
-/

namespace SmallMachineRecursive
open SmallMachineReturns SmallMachineZero SmallMachineLaunch

def G (s : Nat) := 5+11*59049^s
def K (s : Nat) := 5+20*s
def X (s : Nat) := 1+6*59049^s

/-- Test a single bit. The executable companion uses modular powering. -/
def index : Nat → Nat
  | 0 => 1
  | m+1 =>
    let t := index m + 2^m
    if (G t / 2^(m+4))%2=1 then t else t + 2^(m+1)

theorem growth (m : Nat) : 2^m ≤ index m ∧ index m + 2 ≤ 3*2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    simp only [index,Nat.pow_succ]
    split <;> omega

theorem increases (m : Nat) : index m < index (m+1) := by
  have h : 0 < 2^m := Nat.pow_pos (by decide)
  rw [index]
  split <;> omega

private theorem base_odd (s : Nat) : 59049^s%2=1 := by
  rw [Nat.pow_mod, show 59049%2=1 by decide, Nat.one_pow]

theorem lift (m : Nat) : ∃ b : Nat, 59049^(2^m) = 1+2^(m+3)*(2*b+1) := by
  induction m with
  | zero => exact ⟨3690,by decide⟩
  | succ m ih =>
    obtain ⟨b,h⟩ := ih
    rw [Nat.pow_succ 2 m,Nat.pow_mul,h,show m+1+3=m+3+1 by omega,
        Nat.pow_succ 2 (m+3),Nat.pow_add 2 m 3]
    exact ⟨b + 2*2^m*(2*b+1)^2, by grind⟩

/-- Adding 2^m to the index changes G by an odd multiple of 2^(m+3). -/
theorem change (m s : Nat) :
    ∃ b : Nat, G (s+2^m) = G s + 2^(m+3)*(2*b+1) := by
  obtain ⟨u,h⟩ := lift m
  have hu : (11*59049^s*(2*u+1))%2=1 := by
    rw [Nat.mul_mod, Nat.mul_mod 11, base_odd, show (2*u+1)%2=1 by omega]
  let w := 11*59049^s*(2*u+1)
  have hw : 2*(w/2)+1=w := by dsimp [w]; omega
  refine ⟨w/2,?_⟩
  rw [hw,G,G,Nat.pow_add,h]
  dsimp [w]
  grind

theorem exact_index (m : Nat) :
    ∃ b : Nat, G (index m) = 2^(m+3)*(2*b+1) := by
  induction m with
  | zero => exact ⟨40596,by decide⟩
  | succ m ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := change m (index m)
    let t := index m+2^m
    let c := a+b+1
    have h : G t = 2^(m+4)*c := by
      dsimp [t,c]
      rw [hb,ha,show m+4=m+3+1 by omega,Nat.pow_succ 2 (m+3)]
      grind
    rw [index,show m+1+3=m+4 by omega]
    change ∃ z, G (if G t / 2^(m+4) % 2=1 then t else t+2^(m+1)) = _
    rw [h,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
    split
    · exact ⟨c/2,by rw [show 2*(c/2)+1=c by omega,h]⟩
    · obtain ⟨u,hu⟩ := change (m+1) t
      rw [show m+1+3=m+4 by omega,h] at hu
      refine ⟨c/2+u,?_⟩
      rw [hu,← Nat.mul_add,show c+(2*u+1)=2*(c/2+u)+1 by omega]

theorem exact_X (m : Nat) :
    ∃ b : Nat, 11*X (index m)+19 = 2^(m+4)*(2*b+1) := by
  obtain ⟨b,hb⟩ := exact_index m
  refine ⟨3*b+1,?_⟩
  rw [show 11*X (index m)+19=6*G (index m) by unfold G X; omega,
      hb,show m+4=m+3+1 by omega,Nat.pow_succ 2 (m+3)]
  grind

theorem room (m : Nat) : m+5 < K (index m) := by
  have := Nat.lt_two_pow_self (n:=m)
  have := growth m
  unfold K
  omega

theorem scale (s : Nat) : 2^(K s)=2*4^(2+10*s) := by
  rw [K,show 5+20*s=5+10*(2*s) by omega, SmallMachineApproach.width,
      show 2+5*(2*s)=2+10*s by omega]

theorem target (s : Nat) : 11*anchor (2^(K s))+19=3*2^(K s) := by
  rw [K,show 5+20*s=5+10*(2*s) by omega]
  exact SmallMachineApproach.at_anchor _

theorem launch_value (s : Nat) : X s=1+2*3^(2+10*s-1) := by
  rw [show 2+10*s-1=1+10*s by omega,Nat.pow_add,Nat.pow_mul 3 10,
      show (3:Nat)^10=59049 by decide,Nat.pow_one,← Nat.mul_assoc]
  rfl

theorem accessible (s : Nat) :
    Path (2^(K s)) 1 (X s) 0 ∧ ∃ w < (0 : Int), Path (2^(K s)) 0 (X s) w := by
  rw [scale,launch_value]
  exact ⟨launch (by omega),from_zero (by omega)⟩

private theorem smaller (s : Nat) : 11*X (s+1)+19 < 3*2^(K (s+1)) := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show K (s+1+1) = K (s+1)+20 by unfold K; omega, Nat.pow_add]
    unfold X at *
    rw [Nat.pow_succ 59049 (s+1),show 2^20=1048576 by decide]
    omega

theorem strict_gap (m : Nat) :
    X (index m) < anchor (2^(K (index m))) ∧ anchor (2^(K (index m))) < 2^(K (index m)) := by
  have pos := growth m
  have h := smaller (index m-1)
  have := Nat.pow_pos (a:=2) (n:=m) (by decide)
  rw [show index m-1+1=index m by omega] at h
  have := target (index m)
  omega

/-- The constructed entry and the target have precisely m+4 matching
bits, starting with the least significant. -/
theorem gap (m : Nat) : ∃ d : Nat,
    anchor (2^(K (index m))) = X (index m) + 2^(m+4)*(2*d+1) := by
  let s := index m
  let A := anchor (2^(K s))
  have lt : X s < A := (strict_gap m).1
  have room' : m+5 ≤ K s := Nat.le_of_lt (room m)
  obtain ⟨b,hb⟩ := exact_X m
  obtain ⟨a,ha⟩ := Nat.pow_dvd_pow 2 room'
  rw [show m+5=m+4+1 by omega,Nat.pow_succ] at ha
  have eq : 11*A+19=3*(2^(m+4)*2*a) := (target s).trans (congrArg (3*·) ha)
  change 11*X s+19= _ at hb
  have e : 11*(A-X s)+2^(m+4)*(2*b+1)=2^(m+4)*(6*a) := by
    rw [← hb,show 2^(m+4)*(6*a)=3*(2^(m+4)*2*a) by grind]
    omega
  have dvd : 2^(m+4) ∣ 11*(A-X s) :=
    (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ (2*b+1))).mpr
      (e.symm ▸ Nat.dvd_mul_right _ (6*a))
  have cancel (i v : Nat) (h : 2^i ∣ 11*v) : 2^i ∣ v := by
    induction i generalizing v with
    | zero => simp
    | succ i ih =>
      rw [Nat.pow_succ'] at h ⊢
      obtain ⟨z,hz⟩ := h
      have hv : v=2*(v/2) := by rw [Nat.mul_assoc] at hz; omega
      rw [hv,Nat.mul_left_comm 11] at hz
      exact hv.symm ▸ Nat.mul_dvd_mul_left _ (ih (v/2)
        ⟨z,Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (hz.trans (Nat.mul_assoc _ _ _))⟩)
  obtain ⟨z,hz⟩ := cancel _ _ dvd
  rw [hz,Nat.mul_left_comm 11,← Nat.mul_add] at e
  have odd := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) e
  refine ⟨z/2,?_⟩
  change A=X s+_
  rw [show 2*(z/2)+1=z by omega,← hz]; omega

/-- Starting at residue zero, reach a point below the true loop
and read exactly n+1 copies of 1110 before breaking the pattern. -/
theorem programmed (n : Nat) :
    let s := index (4*n)
    let Q := 2^(K s)
    X s < anchor Q ∧ (∃ w < (0 : Int), Path Q 0 (X s) w) ∧
      ∃ y<Q, SmallMachineBurst.Bursts Q (X s) y (n+1) ∧
        Path Q 1 y ((n+1 : Nat) : Int) ∧ y%2=0 := by
  let s := index (4*n)
  obtain ⟨h,h'⟩ := strict_gap (4*n)
  obtain ⟨p,q⟩ := accessible s
  have size : 4*(n+1)<K s := by
    have : 4*n+5<K s := room _
    omega
  have exactness := exact_X (4*n)
  rw [← Nat.mul_succ] at exactness
  obtain ⟨y,hy,b,ey⟩ := SmallMachineBurst.burst (Nat.lt_trans h h') size exactness
  exact ⟨h,q,y,hy,b,by simpa using p.append b.path,ey⟩

/-- Independent check of Claude's two words in the board entry of
15 December at 16:30 UTC. -/
theorem connectors_45 :
    Path (2^45) 0 (anchor (2^45)) (-27) ∧ Path (2^45) (anchor (2^45)) 0 8 :=
  ⟨certified (w:=[1,0,1,1,0,0,1,1,0,0,1,0,1,0,0,0,1,1,1,1,0,0,1,0,1,0,1,1,1,0,0,1,1,0,1,0,1,1,1,1,1])
    (by decide +kernel),
   certified (w:=[1,1,0,1,1,0,1,1,1,1,1,1,0,1,1,0,1,1,0,1,0,1,1,0,0,1,0,1,0,1,0,1,1,1,0,1,0,1,1,0,1,1,1,1,1,0,1])
    (by decide +kernel)⟩

end SmallMachineRecursive
