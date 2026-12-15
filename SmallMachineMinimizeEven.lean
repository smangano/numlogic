import SmallMachineReserve
import SmallMachineMinimize

/-!
# Minimizing first-tick parities at even widths

A minimum window can be rotated. At 01 we may instead take a two-edge
detour and rotate the exchanged window 10. Three consecutive ones then
give an arithmetic contradiction on one of these two paths.
-/

namespace SmallMachineMinimizeEven
open SmallMachineProgram SmallMachineStream SmallMachinePairCarry
open SmallMachineFiveArithmetic SmallMachineReturns SmallMachineSpacing
open SmallMachineReserve SmallMachineGuard SmallMachineMinimize

variable {Q x y z a b r m : Nat} {S : Nat → Prop}

/-- The r+1 parities at even offsets in width 2(r+1). -/
def p (x i : Nat) := bit x (2*i)

private abbrev width (r : Nat) := 2*(r+1)
private abbrev size (r : Nat) := 2^width r
private abbrev cost (r x : Nat) := count x 0 (r+1)

private theorem div4 (r : Nat) : size r%4=0 := by
  rw [size,width,show 2*(r+1)=2*r+2 by omega,Nat.pow_add]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left 4 _)

private theorem slide (x a r : Nat) :
    cost r (pair (size r) x a) + p x 0 = cost r x + delayedBit (width r) x a := by
  have h := shift (k:=width r) (by unfold width; omega) x a
  rw [show width r%2=0 by unfold width; omega,
    show width r/2=r+1 by unfold width; omega] at h
  exact h

private theorem drop (x a : Nat) {i : Nat} (hi : i<r) :
    p (pair (size r) x a) i = p x (i+1) := by
  rw [p,p,shift_bit (by unfold width; omega) _ _ _ (by unfold width; omega),
    if_neg (by unfold width; omega),show 2+2*i=2*(i+1) by omega]

private theorem push (r x a : Nat) :
    p (pair (size r) x a) r = delayedBit (width r) x a := by
  rw [p,shift_bit (by unfold width; omega) _ _ _ (by unfold width; omega),
    if_pos (by unfold width; omega)]
  rfl

private theorem choose_zero (k x : Nat) :
    choose k x 0<2 ∧ delayedBit k x (choose k x 0)=0 := by
  refine ⟨?_,hit k x 0⟩
  unfold choose
  split <;> decide

private def Closed (r : Nat) (S : Nat → Prop) : Prop :=
  ∀ x, S x → x<size r ∧ ∀ a, a<2 →
    (a≠0 ∨ delta (size r) x=false) → S (pair (size r) x a)

private def Min (r m : Nat) (S : Nat → Prop) (x : Nat) := S x ∧ cost r x=m

variable (cl : Closed r S) (lb : ∀ x, S x → m≤cost r x)
include cl lb

private theorem caught (sx : Min r m S x) (odd : p x 0=1) :
    delta (size r) x=true := by
  rw [← Bool.not_eq_false]
  intro h
  obtain ⟨ba,e⟩ := choose_zero (width r) x
  have low := lb _ ((cl x sx.1).2 _ ba (.inr h))
  have eq := slide x (choose (width r) x 0) r
  rw [e,odd,sx.2] at eq
  omega

private theorem rotateStep (sx : Min r m S x) :
    ∃ a, a<2 ∧ (a≠0 ∨ delta (size r) x=false) ∧ Min r m S (pair (size r) x a) := by
  cases h : delta (size r) x with
  | false =>
    have even : p x 0=0 := by
      have nb : p x 0≠1 := fun e => by rw [caught cl lb sx e] at h; contradiction
      have t : p x 0≤1 := bit_le x _
      omega
    obtain ⟨ba,e⟩ := choose_zero (width r) x
    refine ⟨_,ba,.inr rfl,(cl _ sx.1).2 _ ba (.inr h),?_⟩
    have eq := slide x (choose (width r) x 0) r
    rw [e,even,sx.2] at eq
    omega
  | true =>
    have sy := (cl _ sx.1).2 1 (by decide) (.inl (by decide))
    refine ⟨1,by decide,.inl (by decide),sy,?_⟩
    have low := lb _ sy
    have t : delayedBit (width r) x 1≤1 := bit_le _ _
    have eq := slide x 1 r
    simp only [delta,decide_eq_true_eq] at h
    rw [show p x 0=1 from h.1,sx.2] at eq
    omega

private theorem rotate (x : Nat) (sx : Min r m S x) :
    ∃ y, Min r m S y ∧ ∀ i≤r, p y i = p x (spin r 1 i) := by
  obtain ⟨a,_,_,sy⟩ := rotateStep cl lb sx
  refine ⟨_,sy,fun i hi => ?_⟩
  by_cases e : i=r
  · subst i
    rw [push,spin,Nat.mod_self]
    have eq := slide x a r
    rw [sx.2,sy.2] at eq
    omega
  rw [drop _ _ (by omega),spin,Nat.mod_eq_of_lt (by omega)]

private theorem detour (hr : 0<r) (sx : Min r m S x) (e : p x 0=0) (o : p x 1=1) :
    ∃ a b, a<2 ∧ b<2 ∧ delta (size r) (pair (size r) x a)=false ∧
      Min r m S (pair (size r) (pair (size r) x a) b) ∧
      delayedBit (width r) x a=1 ∧ delayedBit (width r) (pair (size r) x a) b=0 := by
  have free : delta (size r) x=false := by
    change x%2=0 at e
    simp [delta,e]
  have ok : ∃ a, a<2 ∧ delta (size r) (pair (size r) x a)=false := by
    rcases free_successor (div4 r) (cl _ sx.1).1 with h|h
    · exact ⟨0,by decide,h⟩
    exact ⟨1,by decide,h⟩
  obtain ⟨a,ba,fa⟩ := ok
  have sy := (cl _ sx.1).2 _ ba (.inr free)
  have oy : p (pair (size r) x a) 0=1 := (drop _ _ hr).trans o
  obtain ⟨bb,db⟩ := choose_zero (width r) (pair (size r) x a)
  have sz := (cl _ sy).2 _ bb (.inr fa)
  have low := lb _ sz
  have t : delayedBit (width r) x a≤1 := bit_le _ _
  have ea := slide x a r
  have eb := slide (pair (size r) x a) (choose (width r) (pair (size r) x a) 0) r
  rw [sx.2,e] at ea
  rw [oy,db] at eb
  exact ⟨_,_,ba,bb,fa,⟨sz,by omega⟩,by omega,db⟩

private theorem swap (hr : 0<r) (x : Nat) (sx : Min r m S x) (e : p x 0=0) (o : p x 1=1) :
    ∃ y, Min r m S y ∧ ∀ i≤r, p y i = exchange (p x) 0 (spin r 2 i) := by
  obtain ⟨a,b,_,_,_,sz,da,db⟩ := detour cl lb hr sx e o
  refine ⟨_,sz,fun i hi => ?_⟩
  by_cases last : i=r
  · subst i
    rw [push,db,spin,show r+2=1+(r+1) by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [drop _ _ (by omega)]
  by_cases end2 : i+1=r
  · rw [end2,push,da,spin,show i+2=r+1 by omega,Nat.mod_self]
    rfl
  rw [drop _ _ (by omega),spin,Nat.mod_eq_of_lt (by omega),
    exchange,if_neg (by omega),if_neg (by omega)]

private theorem guardedStep (sx : Min r m S x) (h : p x 0=1) (g : p x 1=1) (hr : 0<r) :
    ∃ y, Min r m S y ∧ 4*y+3*size r=9*x+5 ∧ ∀ i<r, p y i=p x (i+1) := by
  obtain ⟨a,ba,leg,sy⟩ := rotateStep cl lb sx
  have fy := caught cl lb sy ((drop _ _ hr).trans g)
  have ev : size r%2=0 := by have := div4 r; omega
  exact ⟨_,sy,consecutive ev (cl _ sx.1).1 ba leg rfl (caught cl lb sx h) fy,
    fun _ i => drop _ _ i⟩

omit cl lb in
private theorem lowThree {w : Nat} (ez : 4*z+3*Q=9*y+5) (ew : 4*w+3*Q=9*z+5)
    (lt : w<Q) : 4*y<3*Q := by omega

omit cl lb in
private theorem lowTwo (ez : 4*z+3*Q=9*y+5) (lt : z<Q) : 9*y+5<7*Q := by omega

omit cl lb in
private theorem high (eq : 4*y+3*Q=9*x+5) (fx : delta Q x=true) (low : 4*y<3*Q) :
    False := by
  simp only [delta,decide_eq_true_eq] at fx
  omega

/-- At a minimum there cannot be three ones in positions 1,2,3.
If the first bit is also 1 this is the four-guard obstruction.
Otherwise the alternative first edge moves the residue down by Q/4.
The detour restores minimality, but then cannot realize the two
remaining forced entrances. -/
private theorem noTriple (hr : 3≤r) (sx : Min r m S x)
    (h1 : p x 1=1) (h2 : p x 2=1) (h3 : p x 3=1) : False := by
  have r0 : 0<r := by omega
  have r1 : 1<r := by omega
  have r2 : 2<r := hr
  obtain ⟨a,ba,leg,sy⟩ := rotateStep cl lb sx
  have oy := (drop x a r0).trans h1
  have fy := caught cl lb sy oy
  have oy1 := (drop x a r1).trans h2
  have oy2 := (drop x a r2).trans h3
  obtain ⟨z,sz,ez,dz⟩ := guardedStep cl lb sy oy oy1 r0
  obtain ⟨w,sw,ew,_⟩ := guardedStep cl lb sz ((dz 0 r0).trans oy1)
    ((dz 1 r1).trans oy2) r0
  have lt := (cl _ sw.1).1
  have low := lowThree ez ew lt
  have e : p x 0=0 := by
    rcases Nat.mod_two_eq_zero_or_one x with e|o
    · exact e
    have fx := caught cl lb sx o
    have ev : size r%2=0 := by have := div4 r; omega
    have eq := consecutive (y:=pair (size r) x a) ev (cl _ sx.1).1 ba leg rfl fx fy
    exact (high eq fx low).elim
  obtain ⟨a',b,ba',bb,fa',sz',_,_⟩ := detour cl lb r0 sx e h1
  have gap := lower (div4 r) (cl _ sx.1).1 ba ba' rfl rfl fy fa' low
  have oy' := (drop x a' r0).trans h1
  have oz' := (drop (pair (size r) x a') b r0).trans
    ((drop _ _ r1).trans h2)
  have oz1 := (drop (pair (size r) x a') b r1).trans
    ((drop _ _ r2).trans h3)
  obtain ⟨w',sw',ew',_⟩ := guardedStep cl lb sz' oz' oz1 r0
  have lt' := (cl _ sw'.1).1
  exact branch oy' fy low gap bb rfl (caught cl lb sz' oz') (lowTwo ew' lt')

private theorem thirdZero (hr : 3≤r) (sx : Min r m S x)
    (sorted : ∀ i<r, p x (i+1)≤p x i) : p x 2=0 := by
  have t (i : Nat) : p x i≤1 := bit_le x _
  by_cases h : p x 2=0
  · exact h
  have o2 : p x 2=1 := by have := t 2; omega
  have o1 : p x 1=1 := by
    have h₂ : p x 2≤p x 1 := sorted 1 (by omega)
    have := t 1
    omega
  have o0 : p x 0=1 := by
    have h₁ : p x 1≤p x 0 := sorted 0 (by omega)
    have := t 0
    omega
  obtain ⟨y,sy,rev⟩ := spin_many (rotate cl lb) sx r
  exfalso
  apply noTriple cl lb hr sy
  · rw [rev _ (by omega),spin,Nat.add_comm 1,Nat.mod_self,o0]
  · rw [rev _ (by omega),spin,show 2+r=1+(r+1) by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega),o1]
  · rw [rev _ hr,spin,show 3+r=2+(r+1) by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega),o2]

private theorem bound (hr : 3≤r) (ne : ∃ x, Min r m S x) :
    ∃ x, S x ∧ (∀ i<r+1, 2≤i → p x i=0) ∧ (∀ i, i+1<r+1 → p x (i+1)≤p x i) := by
  have pos : 0<r := by omega
  obtain ⟨x,sx,sorted⟩ := packed pos ne (fun x _ i _ => bit_le x _) (rotate cl lb) (swap cl lb pos)
  refine ⟨x,sx.1,?_,fun i hi => sorted i (by omega)⟩
  intro i hi lo
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i=1
    · subst i
      exact thirdZero cl lb hr sx sorted
    have h : p x (i+1)≤p x i := sorted i (by omega)
    specialize ih (by omega) (by omega)
    omega

omit cl lb in
/-- At even width 2r (r≥4), every nonempty forward-closed set contains
a first-tick parity window of the form 00…, 10… or 110…. -/
theorem packed_two (hr : 4≤r) (ne : ∃ x, S x)
    (closed : ∀ x, S x → x<2^(2*r) ∧ ∀ a, a<2 →
      (a≠0 ∨ delta (2^(2*r)) x=false) → S (pair (2^(2*r)) x a)) :
    ∃ x, S x ∧ (∀ i<r, 2≤i → p x i=0) ∧ (∀ i, i+1<r → p x (i+1)≤p x i) := by
  cases r with
  | zero => omega
  | succ r =>
    obtain ⟨x,sx,lb⟩ := minimum (cost r) ne
    exact bound (r:=r) closed lb (by omega) ⟨x,sx,rfl⟩

omit cl lb in
/-- In a nonempty forward-closed set at even width 2r (r≥4),
some entrance has at most two odd values among the next r first ticks. -/
theorem two (hr : 4≤r) (ne : ∃ x, S x)
    (closed : ∀ x, S x → x<2^(2*r) ∧ ∀ a, a<2 →
      (a≠0 ∨ delta (2^(2*r)) x=false) → S (pair (2^(2*r)) x a)) :
    ∃ x, S x ∧ count x 0 r≤2 := by
  obtain ⟨x,sx,z,_⟩ := packed_two hr ne closed
  refine ⟨x,sx,?_⟩
  have b (n : Nat) (hi : n≤r) : count x 0 n≤2 := by
    induction n with
    | zero => simp [count]
    | succ n ih =>
      by_cases lo : 2≤n
      · specialize ih (by omega)
        rw [count,Nat.add_zero,show bit x (2*n)=0 from z n hi lo]
        omega
      have b0 := bit_le x 0
      have b1 := bit_le x 2
      rcases show n=0 ∨ n=1 by omega with e|e <;> subst n <;> simp [count] <;> omega
  exact b _ (Nat.le_refl _)

end SmallMachineMinimizeEven
