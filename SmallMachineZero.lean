import SmallMachineReturns

/-!
# Two different balanced blocks at low residue zero

Record the number of odd ticks in each pair. Different lists guarantee
different parity words. We show that a single positive-weight return at
0 suffices to make two distinct balanced blocks of every sufficiently
large length in pairs, including powers of two. This file concerns the
low graph. The cyclic high-part construction is in paper/switch-paths.md.
-/

namespace SmallMachineZero
open SmallMachinePairCarry SmallMachineFiveArithmetic SmallMachineReturns

variable {Q x y z : Nat} {s t : List Nat}

/-- Each label is the number (0, 1 or 2) of odd inputs in a pair. -/
inductive Trace (Q : Nat) : Nat → Nat → List Nat → Prop
  | nil (x : Nat) : Trace Q x x []
  | edge {x a : Nat} (lt : x < Q) (bit : a < 2)
      (guard : a ≠ 0 ∨ delta Q x = false) :
      Trace Q x (nextLow Q (nextLow Q x a) 0) [x%2 + (nextLow Q x a)%2]
  | append {x y z : Nat} {s t : List Nat} :
      Trace Q x y s → Trace Q y z t → Trace Q x z (s ++ t)

theorem records {u : Int} (h : Path Q x y u) :
    ∃ w, Trace Q x y w ∧ (w.sum : Int) - w.length = u := by
  induction h with
  | nil x => exact ⟨[], .nil x, by simp⟩
  | edge a b c =>
    exact ⟨_,.edge a b c,by simp [weight]⟩
  | append _ _ ih jh =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := jh
    exact ⟨_,ha.append hb,by rw [List.sum_append,List.length_append]; omega⟩

theorem Trace.copies (h : Trace Q x x s) (n : Nat) :
    ∃ w, Trace Q x x w ∧ w.length = n*s.length ∧ w.sum = n*s.sum := by
  induction n with
  | zero => exact ⟨[], .nil _, by simp⟩
  | succ n ih =>
    obtain ⟨w,hw,hl,hs⟩ := ih
    exact ⟨_,hw.append h,by simp [hl,hs,Nat.succ_mul]⟩

theorem idle (pos : 0 < Q) : Trace Q 0 0 [0] := by
  have e := Trace.edge (a:=0) pos (by decide) (Or.inr (by simp [delta]))
  simpa [nextLow,rule] using e

private theorem place (hq : Q%4 = 0) (lt : 4*x<Q) :
    Trace Q (4*x) (x+Q/4) [0] := by
  have e := Trace.edge (a:=1) lt (by decide) (Or.inl (by decide))
  have eq : nextLow Q (4*x) 1 = 2*x+Q/2 := by
    simp only [nextLow,rule,if_pos (show 4*x%2=0 by omega),Nat.mul_one]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have ne : nextLow Q (2*x+Q/2) 0 = x+Q/4 := by
    simp only [nextLow,rule,if_pos (show (2*x+Q/2)%2=0 by omega),Nat.mul_zero,Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [eq,ne,show (4*x)%2+(2*x+Q/2)%2 = 0 by omega] at e
  exact e

/-- r high-bit insertions fill the base-four positions with ones. -/
private theorem fill (r b : Nat) (pos : 0 < b) (shape : Q = 4^r*b) :
    ∃ x w, Trace Q 0 x w ∧ w.length = r ∧ w.sum = 0 ∧ 3*x+b = Q := by
  induction r generalizing b with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at shape
    exact ⟨0,[],.nil _, rfl, rfl, by omega⟩
  | succ r ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at shape
    obtain ⟨h,w,p,l,c,eq⟩ := ih (4*b) (by omega) shape
    have mul : Q = (4^r*b)*4 := by rw [shape,Nat.mul_comm 4 b,Nat.mul_assoc]
    have hq : Q%4=0 := by omega
    obtain ⟨j,rfl⟩ : ∃ j, h = 4*j := ⟨h/4,by omega⟩
    exact ⟨_,_,p.append (place hq (by omega)),by simp [l], by simp [c], by omega⟩

private theorem odd_eval (ho : x%2=1) : rule false x = (3*x+1)/2 := by
  have h := shortcut (x/2)
  rw [show 2*(x/2)+1 = x by omega] at h
  omega

private theorem finish (hq : Q%4=0) (pos : 4≤Q)
    (eq : 3*x+1=Q ∨ 3*x+2=Q) : Trace Q x 0 [1] := by
  have e := Trace.edge (a:=1) (x:=x) (Q:=Q) (by omega) (by decide) (Or.inl (by decide))
  rcases eq with he|ho
  · have one : x%2=1 := by omega
    have m : nextLow Q x 1 = 0 := by
      rw [nextLow,odd_eval one,Nat.mul_one,show (3*x+1)/2 + Q/2 = Q by omega,Nat.mod_self]
    simpa [m,one,show nextLow Q 0 0=0 by simp [nextLow,rule]] using e
  · have zero : x%2=0 := by omega
    let M := x/2+Q/2
    have m : nextLow Q x 1 = M := by
      simp only [nextLow,rule,if_pos zero,Nat.mul_one]
      exact Nat.mod_eq_of_lt (by omega)
    have one : M%2=1 := by dsimp [M]; omega
    have n : nextLow Q M 0 = 0 := by
      rw [nextLow,odd_eval one,Nat.mul_zero,Nat.add_zero,
        show (3*M+1)/2 = Q by dsimp [M]; omega,Nat.mod_self]
    simpa [m,zero,n,one] using e

/-- A loop with exactly one odd tick fixes any remainder in the odd count. -/
theorem one_odd {k : Nat} (hk : 2 ≤ k) :
    ∃ w, Trace (2^k) 0 0 w ∧ w.length = k/2+1 ∧ w.sum = 1 := by
  let b := 2^(k%2)
  have hb : b=1 ∨ b=2 := by
    rcases Nat.mod_two_eq_zero_or_one k with h|h <;> simp [b,h]
  have shape : 2^k=4^(k/2)*b := by
    rw [show (4:Nat) = 2^2 by decide,← Nat.pow_mul,show b = 2^(k%2) from rfl,
      ← Nat.pow_add, Nat.div_add_mod]
  obtain ⟨x,w,p,l,c,h⟩ := fill (k/2) b (by omega) shape
  have pos : 4 ≤ 2^k := Nat.pow_le_pow_right (n:=2) (by decide) hk
  have hq : 2^k%4=0 := by
    rw [show k=k-2+2 by omega, Nat.pow_add]
    omega
  exact ⟨_,p.append (finish hq pos (by omega)),by simp [l], by simp [c]⟩

private theorem commute_zero (h : 0::s = s ++ [0]) : s.sum = 0 := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    rw [List.cons_append] at h
    obtain ⟨e,d⟩ := List.cons.inj h
    subst a
    simp [ih d]

def TwoBlocks (Q m : Nat) : Prop :=
  ∃ a b, Trace Q 0 0 a ∧ Trace Q 0 0 b ∧
    a.length=m ∧ b.length=m ∧ a.sum=m ∧ b.sum=m ∧ a≠b

/-- Move a spare all-even pair from the end to the beginning. -/
private theorem rotate (pos : 0 < Q) (walk : Trace Q 0 0 s)
    (cnt : s.sum=s.length+1) : TwoBlocks Q s.sum := by
  have a := (idle pos).append walk
  have b := walk.append (idle pos)
  refine ⟨_,_,a,b,?_,?_,?_,?_,?_⟩
  · simp [cnt]
  · simp [cnt]
  · simp
  · simp
  · intro he
    have := commute_zero (s:=s) he
    omega

/-- Every sufficiently large length m can be filled. Divide m by the odd
count in the positive loop. The quotient gives its multiplicity and the
remainder is made up with one-odd loops. Reserve one idle pair. -/
theorem blocks {k : Nat} (hk : 2 ≤ k) (walk : Trace (2^k) 0 0 s)
    (surplus : s.length < s.sum) {m : Nat}
    (large : (s.sum*(k/2)+1)*s.sum ≤ m) : TwoBlocks (2^k) m := by
  let n := m/s.sum
  let j := m%s.sum
  have ht : 0 < s.sum := by omega
  have small : j < s.sum := Nat.mod_lt m ht
  have many : s.sum*(k/2)+1 ≤ n := (Nat.le_div_iff_mul_le ht).mpr large
  have eq : n*s.sum+j=m := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod m s.sum
  have cost := Nat.mul_le_mul_left n (show s.length+1 ≤ s.sum by omega)
  rw [Nat.mul_add,Nat.mul_one] at cost
  have overhead := Nat.mul_le_mul_right (k/2) (Nat.le_of_lt small)
  obtain ⟨p,wp,lp,cp⟩ := walk.copies n
  obtain ⟨w,hw,lw,cw⟩ := one_odd hk
  obtain ⟨f,wf,lf,cf⟩ := hw.copies j
  rw [lw,Nat.mul_add,Nat.mul_one] at lf
  rw [cw,Nat.mul_one] at cf
  have room : p.length+f.length < m := by omega
  let d := m-(p.length+f.length+1)
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  obtain ⟨b,wb,lb,cb⟩ := (idle pos).copies d
  simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,
    Nat.zero_add,Nat.mul_one,Nat.mul_zero] at lb cb
  have sum : (p++f++b).sum=m := by rw [List.sum_append,List.sum_append]; omega
  have len : (p++f++b).length+1=m := by
    rw [List.length_append,List.length_append]
    dsimp [d] at lb
    omega
  rw [← sum]
  exact rotate pos ((wp.append wf).append wb) (sum.trans len.symm)

/-- Sufficient condition at each fixed width. No bound on the positive
loop's length is required. This theorem is about the low graph only. -/
theorem positive_suffices {k : Nat} (hk : 2 ≤ k) {u : Int}
    (path : Path (2^k) 0 0 u) (hu : 0 < u) :
    ∃ m₀, ∀ m ≥ m₀, TwoBlocks (2^k) m := by
  obtain ⟨_,h,e⟩ := records path
  exact ⟨_,fun _ large => blocks hk h (by omega) large⟩

/-- A reachable positive loop need not itself be based at 0 if there
is a path back. Repeat it enough times to pay for both connectors. -/
theorem via_detour {k : Nat} (hk : 2 ≤ k) {u v w : Int}
    (into : Path (2^k) 0 x u) (back : Path (2^k) x 0 v)
    (loop : Path (2^k) x x w) (hw : 0 < w) :
    ∃ m₀, ∀ m ≥ m₀, TwoBlocks (2^k) m := by
  let n := (-(u+v)).toNat+1
  have large : -(u+v) < (n : Int) := by dsimp [n]; omega
  have bound := Int.mul_le_mul_of_nonneg_left (show 1 ≤ w by omega)
      (show (0 : Int) ≤ n by omega)
  rw [Int.mul_one] at bound
  exact positive_suffices hk ((into.append (loop.copies n)).append back) (by omega)

/-- A certificate uses the low graph only. Residues, guards and weights
are reconstructed from the controls in time order. -/
def check (Q : Nat) : List Nat → Nat → Nat → Int → Bool
  | [], x, y, u => decide (x=y ∧ u=0)
  | a::rest, x, y, u =>
    let m := nextLow Q x a
    decide (x<Q ∧ a<2 ∧ (a ≠ 0 ∨ delta Q x = false)) &&
      check Q rest (nextLow Q m 0) y (u - weight x m)

theorem certified {w : List Nat} {u : Int} (h : check Q w x y u = true) :
    Path Q x y u := by
  induction w generalizing x u with
  | nil =>
    simp only [check,decide_eq_true_eq] at h
    rw [h.1,h.2]
    exact .nil y
  | cons a w ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨lt,bit,g⟩,ok⟩ := h
    have p := (Path.edge lt bit g).append (ih ok)
    rw [show weight x (nextLow Q x a) + (u - weight x (nextLow Q x a)) = u by omega] at p
    exact p

theorem five_positive : Path (2^5) 0 0 1 :=
  certified (w:=[1,0,1,0,0,0,1,0,1,0,1,0,1,1,0,1]) (by decide +kernel)

theorem eight_positive : Path (2^8) 0 0 1 :=
  certified (w:=[1,0,1,1,0,1,0,1,0,0,0,0,1,0,0,0,1,0,0,1,0,1,0,1]) (by decide +kernel)

theorem six_joined : Balanced (2^6) :=
  join ⟨1, by decide, certified (w:=[1,0,0,0,1,1,1,0,1]) (by decide +kernel)⟩
    ⟨-1, by decide, certified (w:=[1,0,1,1,0]) (by decide +kernel)⟩

/-- The two controls 1,0 give parities 11,10 at a moving residue.
This is a loop of the low graph only. Its weight is +1. -/
private theorem four_ticks (d : Nat) :
    Path (44*d+32) (12*d+7) (12*d+7) 1 := by
  have first : Path (44*d+32) (12*d+7) (16*d+9) 1 := by
    apply edge (a:=1) (m:=40*d+27) (by omega) (by decide) (Or.inl (by decide))
    · rw [nextLow,odd_eval (by omega),Nat.mul_one,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [nextLow,odd_eval (by omega),Nat.mul_zero,Nat.add_zero,
        show (3*(40*d+27)+1)/2 = 16*d+9+(44*d+32) by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    · unfold weight; omega
  have second : Path (44*d+32) (16*d+9) (12*d+7) 0 := by
    apply edge (a:=0) (m:=24*d+14) (by omega) (by decide)
    · right; simp [delta]; omega
    · rw [nextLow,odd_eval (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [nextLow,rule,if_pos (show (24*d+14)%2=0 by omega),Nat.mul_zero,Nat.add_zero]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · unfold weight; omega
  exact first.append second

def anchor (Q : Nat) := (3*Q-19)/11

theorem anchor_shape (j : Nat) : ∃ d : Nat, 2^(5+10*j) = 44*d+32 := by
  induction j with
  | zero => exact ⟨0,rfl⟩
  | succ j ih =>
    obtain ⟨d,hd⟩ := ih
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.pow_add,hd,show (2:Nat)^10=1024 by decide]
    exact ⟨1024*d+744,by omega⟩

theorem positive_loop (j : Nat) :
    let Q := 2^(5+10*j)
    Path Q (anchor Q) (anchor Q) 1 := by
  obtain ⟨d,hd⟩ := anchor_shape j
  dsimp only
  rw [hd,show anchor (44*d+32) = 12*d+7 by unfold anchor; omega]
  exact four_ticks d

/-- Connectivity alone suffices along the progression. -/
theorem connected_suffices (j : Nat) {u v : Int}
    (into : Path (2^(5+10*j)) 0 (anchor (2^(5+10*j))) u)
    (back : Path (2^(5+10*j)) (anchor (2^(5+10*j))) 0 v) :
    ∃ m₀, ∀ m ≥ m₀, TwoBlocks (2^(5+10*j)) m :=
  via_detour (by omega) into back (positive_loop j) (by decide)

theorem connected_examples :
    (Path (2^5) 0 (anchor (2^5)) (-4) ∧ Path (2^5) (anchor (2^5)) 0 1) ∧
    (Path (2^15) 0 (anchor (2^15)) (-10) ∧ Path (2^15) (anchor (2^15)) 0 7) :=
  ⟨⟨certified (w:=[1,0,1,0,0,0,1,0]) (by decide +kernel),
    certified (w:=[0,0,0,1]) (by decide +kernel)⟩,
   ⟨certified (w:=[1,1,0,0,1,1,0,1,1,1,1,1,1,0]) (by decide +kernel),
    certified (w:=[0,1,0,1,0,0,0,1,1,0,1,1,0,1,1,0]) (by decide +kernel)⟩⟩

end SmallMachineZero
