import SmallMachineTail
import SmallMachineFiveSamples

/-!
# How long must the approach to the positive loop be?

At an odd switch width k = 2r+1, the first r pairs out of zero write
base-four digits 0 or 1. A fixed number of further pairs cannot get to
the residue (3·2^k - 19)/11 at arbitrarily large widths. We allow all
controls to change with the width, including those in the initial r pairs.
-/

namespace SmallMachineApproach
open SmallMachinePairCarry SmallMachineFiveArithmetic SmallMachineTail SmallMachineZero

variable {x y Q i d r n u t B : Nat}

/-- Upper bound on every suffix of the base-four word. -/
def Sparse (d x : Nat) : Prop :=
  3*x < 4^d ∧ ∀ s ≤ d, 3*(x % 4^s) < 4^s

theorem Sparse.extend {a : Nat} (h : Sparse d x) (bit : a < 2) :
    Sparse (d+1) (x+4^d*a) := by
  have bound : 3*(x+4^d*a) < 4^(d+1) := by
    rw [Nat.pow_succ]
    have := h.1
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;> simp <;> omega
  refine ⟨bound, fun s hs => ?_⟩
  by_cases hsd : s ≤ d
  · rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 4 hsd),Nat.add_mul_mod_self_left,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 4 hsd)]
    exact h.2 s hsd
  · rw [show s=d+1 by omega,Nat.mod_eq_of_lt (by omega)]
    exact bound

private theorem write_bit {a : Nat} (shape : Q=2*4^(i+1)*4^d)
    (hx : Sparse d x) (bit : a<2) :
    let z := 2*4^(i+1)*x
    let m := nextLow Q z a
    z%2=0 ∧ m%2=0 ∧ nextLow Q m 0 = 2*4^i*(x+4^d*a) := by
  let w := 4^i*(x+4^d*a)
  have lt := Nat.mul_lt_mul_of_pos_left (hx.extend bit).1
    (Nat.pow_pos (a:=4) (n:=i) (by decide))
  rw [Nat.pow_succ] at lt shape
  have hQ : Q=8*(4^i*4^d) := by rw [shape]; grind
  have low : 4*w<Q := by
    dsimp [w]
    rw [show 4^i*(3*(x+4^d*a))=3*(4^i*(x+4^d*a)) by grind,
        show 4^i*(4^d*4)=4*(4^i*4^d) by grind] at lt
    omega
  have hz : 2*4^(i+1)*x = 8*(4^i*x) := by rw [Nat.pow_succ]; grind
  have hm : nextLow Q (2*4^(i+1)*x) a = 4*w := by
    rw [nextLow,hz,rule,if_pos (by omega),show 8*(4^i*x)/2=4*(4^i*x) by omega,
        show Q/2=4*(4^i*4^d) by omega,
        show 4*(4^i*x)+4*(4^i*4^d)*a=4*w by dsimp [w]; grind,
        Nat.mod_eq_of_lt low]
  dsimp only
  rw [hm]
  refine ⟨by omega, by omega, ?_⟩
  rw [nextLow,rule,if_pos (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  dsimp [w]
  rw [Nat.mul_assoc 2]
  omega

private theorem strip {z : Nat} (shape : Q=2*4^i*4^d)
    (hx : Sparse d x) (start : z=2*4^i*x) (hy : y%2=1)
    (walk : Walk Q z y n u) :
    ∃ t X, n=i+t ∧ Sparse (i+d) X ∧ Walk Q (2*X) y t u := by
  induction i generalizing d z x n u with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at start
    subst z
    exact ⟨n,x,by omega,by simpa using hx,walk⟩
  | succ i ih =>
    cases walk with
    | nil =>
      rw [start,Nat.mul_assoc] at hy
      omega
    | @cons z a y t u lt bit guard rest =>
      subst z
      obtain ⟨he,hm,hs⟩ := write_bit shape hx bit
      rw [he,hm,Nat.zero_add]
      have eq : Q=2*4^i*4^(d+1) := by rw [shape,Nat.pow_succ,Nat.pow_succ]; grind
      obtain ⟨l,X,hl,hX,w⟩ := ih eq (hx.extend bit) hs rest
      exact ⟨l,X,by omega,by rw [show i+1+d=i+(d+1) by omega]; exact hX,w⟩

/-- The prefix is forced to consist of r all-even pairs, for every path
from zero to an odd residue, even when some initial controls are zero. -/
theorem even_prefix (hy : y%2=1) (walk : Walk (2*4^r) 0 y n u) :
    ∃ t X, n=r+t ∧ Sparse r X ∧ Walk (2*4^r) (2*X) y t u := by
  exact strip (i:=r) (d:=0) (x:=0) (by simp)
    ⟨by decide,by simp⟩ (by simp) hy walk

/-- Clear the denominator of the target. The constant h is
19·4^t+11B for the ordinary affine numerator B. -/
theorem path_constant {z : Nat} (target : 11*y+19=3*Q)
    (even : Q%2=0) (tail : Walk Q z y t u) :
    ∃ c h, Q*c = 11*3^u*z+h ∧ h%11≠0 ∧ h ≤ 24*(3^u*4^t) := by
  obtain ⟨B,bound,aff⟩ := affine even tail
  have dvd : Q ∣ 11*(3^u*z+B)+19*4^t := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_add_mod,← Nat.mul_mod_mod 11,← aff,Nat.mul_mod_mod,Nat.mod_add_mod,
      show 11*(4^t*y)+19*4^t=4^t*(11*y+19) by grind,target,← Nat.mul_assoc]
    exact Nat.mul_mod_left _ Q
  obtain ⟨w,hw⟩ := dvd
  refine ⟨w,19*4^t+11*B,by rw [← hw]; grind,?_,?_⟩
  · rw [Nat.add_mul_mod_self_left]
    clear hw tail bound aff
    induction t with
    | zero => decide
    | succ t ih =>
      rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_mod]
      have := Nat.mod_lt (19*4^t) (show 0<11 by decide)
      omega
  · have e : 4^t ≤ 3^u*4^t := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have f := Nat.le_trans bound (Nat.mul_le_mul_left _ (Nat.sub_le (4^t) 1))
    have := Nat.add_le_add (Nat.mul_le_mul_left 57 e) (Nat.mul_le_mul_left 11 f)
    omega

/-- Each sufficiently long suffix of the written digits yields a
small integer. Five carefully spaced suffix lengths will be incompatible. -/
private theorem sample {H s : Nat} (sparse : Sparse r x)
    (dvd : 4^r ∣ 11*3^u*x+H) (small : 3*H ≤ 3^u*4^s) (high : s ≤ r) :
    ∃ c : Nat, c < 4 * 3^u ∧ (4^s*c) % (11*3^u) = H % (11*3^u) := by
  have dv : 4^s ∣ 11*3^u*(x%4^s)+H := by
    have sub := Nat.dvd_trans (Nat.pow_dvd_pow 4 high) dvd
    rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_add_mod,Nat.mul_mod_mod,
      Nat.mod_add_mod]
    exact Nat.mod_eq_zero_of_dvd sub
  obtain ⟨c,hc⟩ := dv
  refine ⟨c,?_,by rw [← hc,Nat.add_comm,Nat.add_mul_mod_self_left]⟩
  have a := Nat.mul_lt_mul_of_pos_left (sparse.2 s high)
      (Nat.pow_pos (a:=3) (n:=u) (by decide))
  rw [Nat.mul_left_comm (3^u) 3] at a
  rw [Nat.mul_assoc 11] at hc
  apply Nat.lt_of_mul_lt_mul_left (a:=4^s)
  rw [Nat.mul_left_comm (4^s) 4, Nat.mul_comm (4^s) (3^u)]
  omega

/-- A bound on the size of H controls the possible digit length. -/
theorem sparse_limit {H b : Nat} (sparse : Sparse r x)
    (dvd : 4^r ∣ 11*3^u*x+H) (nz : H%11≠0) (small : 3*H ≤ 3^u*4^b) :
    r < b+4*3^(u-1) := by
  apply Nat.lt_of_not_le
  intro big
  apply SmallMachineFiveSamples.impossible_short (u:=u) (b:=b) nz
  intro j hj
  have := Nat.mul_le_mul_right (3^(u-1)) (show j≤4 by omega)
  refine sample sparse dvd (Nat.le_trans small ?_) (by omega)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem approach_bound (target : 11*y+19=3*(2*4^r))
    (walk : Walk (2*4^r) 0 y n u) :
    ∃ t, n=r+t ∧ u ≤ 2*t ∧ r ≤ t+2+4*3^(u-1) := by
  obtain ⟨t,X,hn,sparse,tail⟩ := even_prefix (by omega) walk
  obtain ⟨c,h,hc,nz,small⟩ := path_constant target (by omega) tail
  let H := h/2
  have ex : 2*(4^r*c) = 2*(11*3^u*X)+h := by
    rw [← Nat.mul_assoc,hc]
    grind
  have he : 2*H=h := by dsimp [H]; omega
  have dvd : 4^r ∣ 11*3^u*X+H := ⟨c,by omega⟩
  have nz' : H%11≠0 := by omega
  refine ⟨t,hn,odd_le tail,?_⟩
  have height : 3*H ≤ 3^u*4^(t+3) := by
    rw [Nat.pow_add,show 4^3=64 by decide,← Nat.mul_assoc]
    omega
  have := sparse_limit sparse dvd nz' height
  omega

theorem width (j : Nat) : 2^(5+10*j) = 2*4^(2+5*j) := by
  rw [show (4:Nat)=2^2 by decide,← Nat.pow_mul,← Nat.pow_succ',show (2*(2+5*j)).succ=5+10*j by omega]

theorem at_anchor (j : Nat) :
    11 * anchor (2^(5+10*j)) + 19 = 3 * 2^(5+10*j) := by
  obtain ⟨d,hd⟩ := anchor_shape j
  unfold anchor
  omega

/-- A bound on the part of the approach after the first 2+5j pairs
imposes a finite bound on j. The controls can depend arbitrarily on j. -/
theorem no_bounded_tail {j T : Nat}
    (walk : Walk (2^(5+10*j)) 0 (anchor (2^(5+10*j))) n u)
    (short : n ≤ (2+5*j)+T) : 5*j ≤ T+4*3^(2*T-1) := by
  have eq := at_anchor j
  rw [width j] at walk eq
  obtain ⟨l,hl,count,upper⟩ := approach_bound eq walk
  have := Nat.pow_le_pow_right (n:=3) (by decide) (show u-1 ≤ 2*T-1 by omega)
  omega

theorem connectors_25 :
    SmallMachineReturns.Path (2^25) 0 (anchor (2^25)) (-17) ∧
    SmallMachineReturns.Path (2^25) (anchor (2^25)) 0 4 :=
  ⟨certified (w:=[1,0,0,0,0,0,0,1,1,1,1,0,1,0,1,1,1,1,0,0,0,1,1,1,0,0,1]) (by decide +kernel),
   certified (w:=[0,1,1,0,1,1,0,1,1,0,1,0,0,0,1,1,0,1,1]) (by decide +kernel)⟩

theorem connectors_35 :
    SmallMachineReturns.Path (2^35) 0 (anchor (2^35)) (-18) ∧
    SmallMachineReturns.Path (2^35) (anchor (2^35)) 0 14 :=
  ⟨certified (w:=[1,0,0,1,1,0,0,1,1,1,0,1,0,0,0,0,0,1,0,1,1,1,1,1,1,1,0,0,1,0,1,0,1,0,0,1,0]) (by decide +kernel),
   certified (w:=[0,0,1,1,1,0,0,1,0,1,1,1,0,1,1,0,0,1,0,1,0,0,0,1,1,1,0,1,1,0,0,1,1,1,1,0,1]) (by decide +kernel)⟩

end SmallMachineApproach
