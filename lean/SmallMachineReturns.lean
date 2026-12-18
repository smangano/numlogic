import SmallMachinePairCarry

/-!
# Joining returns in the two-tick low graph

Each edge consumes two ticks and has weight (number of odd inputs) - 1.
A return of nonzero weight cannot be a repetition of 10. Two returns
with opposite signs yield a balanced return with a nonzero-weight prefix.
These are statements about the low-residue graph. Closing the packed
high polynomials on an arbitrary walk is a separate step.
-/

namespace SmallMachineReturns
open SmallMachinePairCarry SmallMachineFiveArithmetic

variable {Q x y z : Nat} {u v : Int}

def weight (L M : Nat) : Int := (L%2 : Nat) + ((M%2 : Nat) : Int) - 1

/-- The two-tick graph from switch-paths.md. Only the first tick is guarded. -/
inductive Path (Q : Nat) : Nat → Nat → Int → Prop
  | nil (x : Nat) : Path Q x x 0
  | edge {x a : Nat} (lt : x < Q) (bit : a < 2)
      (guard : a ≠ 0 ∨ delta Q x = false) :
      Path Q x (nextLow Q (nextLow Q x a) 0) (weight x (nextLow Q x a))
  | append {x y z : Nat} {u v : Int} :
      Path Q x y u → Path Q y z v → Path Q x z (u+v)

theorem Path.copies (h : Path Q x x u) (n : Nat) : Path Q x x (n*u) := by
  induction n with
  | zero => simpa using Path.nil (Q:=Q) x
  | succ n ih =>
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
    exact ih.append h

def Negative (Q : Nat) : Prop := ∃ w < (0 : Int), Path Q 1 1 w
def Positive (Q : Nat) : Prop := ∃ w > (0 : Int), Path Q 1 1 w
def Balanced (Q : Nat) : Prop :=
  ∃ w > (0 : Int), Path Q 1 1 w ∧ Path Q 1 1 (-w)

theorem balanced_path (h : Balanced Q) : Path Q 1 1 0 := by
  obtain ⟨w,_,a,b⟩ := h
  rw [← show w + -w = 0 by omega]; exact a.append b

theorem join (p : Positive Q) (n : Negative Q) : Balanced Q := by
  obtain ⟨u,hu,hp⟩ := p
  obtain ⟨v,hv,hn⟩ := n
  have left := hp.copies (-v).toNat
  have right := hn.copies u.toNat
  rw [Int.toNat_of_nonneg (by omega), Int.neg_mul, Int.mul_comm v u] at left
  rw [Int.toNat_of_nonneg (by omega)] at right
  refine ⟨-(u*v), ?_, left, ?_⟩
  · have := Int.mul_pos hu (show 0 < -v by omega)
    rw [Int.mul_neg] at this
    exact this
  · simpa using right

/-- A negative loop can be repeated to absorb the cost of both connectors. -/
theorem detour (a : Path Q 1 x u) (b : Path Q x 1 v)
    {w : Int} (loop : Path Q x x w) (neg : w < 0) : Negative Q := by
  let n := (u+v).toNat+1
  have large : u+v < (n : Int) := by dsimp [n]; omega
  have bound := Int.mul_le_mul_of_nonneg_left (show w ≤ -1 by omega)
      (show (0 : Int) ≤ n by omega)
  rw [Int.mul_neg,Int.mul_one] at bound
  exact ⟨u+n*w+v, by omega, (a.append (loop.copies n)).append b⟩

/-- Simple certificate interface for concrete walks and families. -/
theorem edge {a m : Nat} (lt : x < Q) (bit : a < 2)
    (guard : a ≠ 0 ∨ delta Q x = false)
    (first : nextLow Q x a = m) (second : nextLow Q m 0 = y)
    (val : weight x m = u) : Path Q x y u := by
  have h := Path.edge lt bit guard
  rw [first,second,val] at h
  exact h

theorem zero_loop (pos : 0 < Q) : Path Q 0 0 (-1) := by
  apply edge (a:=0) (m:=0) pos (by decide)
  · right; simp [delta]
  · simp [nextLow,rule]
  · simp [nextLow,rule]
  · decide

theorem down (lt : 4*x < Q) : Path Q (4*x) x (-1) := by
  have half : (4*x)%2 = 0 := by omega
  have pair : (2*x)%2 = 0 := by omega
  apply edge (a:=0) (m:=2*x) lt (by decide)
  · right; simp [delta,half]
  · simp only [nextLow,rule,if_pos half,Nat.mul_zero,Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [nextLow,rule,if_pos pair,Nat.mul_zero,Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp [weight,half,pair]

theorem slide (n : Nat) (lt : 4^n*x < Q) : Path Q (4^n*x) x (-(n : Int)) := by
  induction n with
  | zero => simpa using Path.nil (Q:=Q) x
  | succ n ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at lt ⊢
    have h := (down lt).append (ih (by omega))
    rw [show -((n+1 : Nat) : Int) = -1 + -(n : Int) by omega]; exact h

theorem insert (x : Nat) (hq : Q%4=0) (lt : 4*x<Q) :
    Path Q (4*x) (x+Q/4) (-1) := by
  have fst : (4*x)%2=0 := by omega
  have mid : (2*x+Q/2)%2=0 := by omega
  apply edge (a:=1) (m:=2*x+Q/2) lt (by decide) (Or.inl (by decide))
  · simp only [nextLow,rule,if_pos fst,Nat.mul_one]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [nextLow,rule,if_pos mid,Nat.mul_zero,Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp [weight,fst,mid]

theorem start (hq : Q%4=0) (pos : 0<Q) : Path Q 0 (Q/4) (-1) := by
  simpa using insert 0 hq (by omega)

theorem even_exit (r : Nat) : Path (4^(r+1)) 0 1 (-(r+1 : Nat) : Int) := by
  rw [Nat.pow_succ]
  have h : 0 < 4^r := Nat.pow_pos (by decide)
  have a := start (Q:=4^r*4) (by omega) (by omega)
  rw [show 4^r*4/4 = 4^r*1 by omega] at a
  have both := a.append (slide r (by omega))
  rw [show -((r+1 : Nat) : Int) = -1 + -(r : Int) by omega]; exact both

/-- The odd-width route passes through 34 at every width from 7 on. -/
private theorem tail26 (big : 26 < Q) : Path Q 26 1 (-2) := by
  have a : Path Q 26 20 0 := by
    apply edge (a:=0) (m:=13) big (by decide) (Or.inr (by simp [delta]))
    · simp [nextLow,show rule false 26 = 13 by decide,Nat.mod_eq_of_lt (show 13<Q by omega)]
    · simp [nextLow,show rule false 13 = 20 by exact shortcut 6,Nat.mod_eq_of_lt (show 20<Q by omega)]
    · decide
  have b : Path Q 5 4 0 := by
    apply edge (a:=0) (m:=8) (by omega) (by decide)
    · right; simp [delta]; omega
    · simp [nextLow,show rule false 5 = 8 by exact shortcut 2,Nat.mod_eq_of_lt (show 8<Q by omega)]
    · simp [nextLow,show rule false 8 = 4 by decide,Nat.mod_eq_of_lt (show 4<Q by omega)]
    · decide
  exact ((a.append (down (x:=5) (by omega))).append b).append (down (x:=1) (by omega))

private theorem tail34 (big : 34 < Q) : Path Q 34 1 (-2) := by
  have a : Path Q 34 26 0 := by
    apply edge (a:=0) (m:=17) big (by decide) (Or.inr (by simp [delta]))
    · simp [nextLow,show rule false 34 = 17 by decide,Nat.mod_eq_of_lt (show 17<Q by omega)]
    · simp [nextLow,show rule false 17 = 26 by exact shortcut 8,Nat.mod_eq_of_lt (show 26<Q by omega)]
    · decide
  exact a.append (tail26 (by omega))

theorem odd_exit (r : Nat) : Path (128*4^r) 0 1 (-5 - (r : Int)) := by
  have h : 0 < 4^r := Nat.pow_pos (by decide)
  have a := start (Q:=128*4^r) (by omega) (by omega)
  rw [show 128*4^r/4 = 4*(4*(4^r*2)) by omega] at a
  have b := a.append (down (by omega))
  have c := b.append (insert _ (by omega) (by omega))
  rw [show 4^r*2+128*4^r/4=4^r*34 by omega] at c
  have d := (c.append (slide r (by omega))).append (tail34 (by omega))
  rw [show -5-(r : Int) = -1 + -1 + -1 + -(r : Int) + -2 by omega]
  exact d

private theorem five_exit : Path 32 0 1 (-4) := by
  have a : Path 32 0 8 (-1) := start (by decide) (by decide)
  have b : Path 32 2 26 0 := by
    exact edge (a:=1) (m:=17) (by decide) (by decide) (Or.inl (by decide))
      (by decide) (by simp [nextLow, show rule false 17 = 26 from shortcut 8]) (by decide)
  exact ((a.append (down (x:=2) (by decide))).append b).append (tail26 (by decide))

theorem exit_zero {k : Nat} (hk : 5 ≤ k) :
    ∃ v < (0 : Int), Path (2^k) 0 1 v := by
  by_cases h5 : k = 5
  · subst k; exact ⟨-4, by decide, five_exit⟩
  rcases Nat.mod_two_eq_zero_or_one k with h|h
  · let r := k/2 - 1
    rw [show k = 2*(r+1) by dsimp [r]; omega,Nat.pow_mul]
    exact ⟨_,by omega,even_exit r⟩
  · let r := (k-7)/2
    rw [show k = 7+2*r by dsimp [r]; omega,Nat.pow_add,Nat.pow_mul]
    exact ⟨_,by omega,odd_exit r⟩

/-- Finding a path into 0 with *any* weight suffices for the negative side. -/
theorem negative_of_hits_zero {k : Nat} (hk : 5 ≤ k) (h : Path (2^k) 1 0 u) :
    Negative (2^k) := by
  obtain ⟨_,_,out⟩ := exit_zero hk
  exact detour h out (zero_loop (Nat.pow_pos (by decide))) (by decide)

end SmallMachineReturns
