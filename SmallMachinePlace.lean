import SmallMachineProgram

/-!
# Programming the parity prefix without choosing the machine width

A control at position h among the first r pairs inserts a bit in the
sparse number at position 2h+1. Controls at just 0, 2 and h suffice.
-/

namespace SmallMachinePlace
open SmallMachineReturns SmallMachineRecursive SmallMachineProgram

/-- A base-four word formed only from digits zero and one. -/
inductive Digits : Nat → Nat → Prop
  | empty : Digits 0 0
  | add {r x : Nat} (a : Nat) (bit : a<2) (prev : Digits r x) :
      Digits (r+1) (x+4^r*a)

variable {r x h s m : Nat}

theorem write_digits (w : Digits r x) {b : Nat} (pos : 0<b) :
    x < 4^r ∧ Path (4^r*b) 0 (x*b) (-(r : Int)) := by
  induction w generalizing b with
  | empty => exact ⟨by decide,by simpa using Path.nil (Q:=b) 0⟩
  | @add r x a bit prev ih =>
    obtain ⟨lt,p⟩ := ih (b:=4*b) (by omega)
    have low := Nat.mul_lt_mul_of_pos_right lt pos
    rw [Nat.pow_succ, Nat.mul_assoc]
    rw [show x*(4*b)=4*(x*b) by grind] at p
    rw [show 4^r*(4*b)=4*(4^r*b) by grind] at p ⊢
    rw [show -((r+1 : Nat) : Int) = -(r : Int) + -1 by omega]
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
    · simp only [Nat.mul_zero,Nat.add_zero]
      exact ⟨by omega,p.append (down (by omega))⟩
    · simp only [Nat.mul_one]
      refine ⟨by omega,?_⟩
      rw [Nat.add_mul]
      have edge := SmallMachineReturns.insert (x*b) (Q:=4*(4^r*b)) (by omega) (by omega)
      rw [show 4*(4^r*b)/4=4^r*b by omega] at edge
      exact p.append edge

theorem Digits.pad (w : Digits h x) (size : h ≤ r) : Digits r x := by
  induction r with
  | zero => simpa [show h=0 by omega] using w
  | succ r ih =>
    by_cases e : h=r+1
    · rwa [e] at w
    · simpa using Digits.add 0 (by decide) (ih (by omega))

theorem three_bits (hh : 3≤h) (size : h<r) :
    Path (2*4^r) 0 (34+2*4^h) (-(r : Int)) := by
  have seed : Digits 3 17 :=
    .add 1 (by decide) (.add 0 (by decide) (.add 1 (by decide) .empty))
  have digits : Digits r (17+4^h) := by
    apply Digits.pad (h:=h+1) _ size
    simpa using Digits.add 1 (by decide) (seed.pad hh)
  have p := (write_digits digits (b:=2) (by decide)).2
  rwa [Nat.mul_comm (4^r) 2,show (17+4^h)*2=34+2*4^h by omega] at p

theorem placed (pos : 0<s) (size : 3+10*s<r) :
    Path (2^(2*r+1)) 0 (X s) (-(r : Int)-2) := by
  let h := 3+10*s
  have large : 8*4^h ≤ 2*4^r := by
    have e : h+1≤r := size
    have := Nat.pow_le_pow_right (n:=4) (by decide) e
    rw [Nat.pow_succ] at this
    omega
  have p := (three_bits (h:=h) (by dsimp [h]; omega) size).append
    (SmallMachineLaunch.raised (by dsimp [h]; omega) large)
  rw [Nat.pow_succ',Nat.pow_mul,launch_value,
      show 2+10*s-1=h-2 by dsimp [h]; omega]
  exact p

/-- All m-bit strings occur at one width. The same indices work at
every larger odd width. Only the position of the third inserted bit
depends on the requested string. -/
theorem universal (r m : Nat) (large : 4+10*(2^(m+1)-1) ≤ r)
    (w : Nat → Fin 2) :
    let s := schedule w m
    let p := actual (2*r+1) (X s) 1
    Path (2^(2*r+1)) 0 (X s) (-(r : Int)-2) ∧
      p 0=1 ∧ p 1=1 ∧ p 2=1 ∧ p 3=0 ∧ ∀ i<m, p (i+4)=(w i).val := by
  let s := schedule w m
  have bounds : 2^m≤s ∧ s<2^(m+1) := schedule_size w m
  have := Nat.lt_two_pow_self (n:=m)
  have small : m+4<K s := by unfold K; omega
  have big : m+4<2*r+1 := by omega
  have eq (i : Nat) (hi : i<m+4) :
      actual (2*r+1) (X s) 1 i = actual (K s) (X s) 1 i :=
    (actual_bit (y:=X s) 1 (by omega) rfl).trans
      (actual_bit (y:=X s) 1 (by omega) rfl).symm
  obtain ⟨_,a,b,c,d,f⟩ := prescribe w m
  exact ⟨placed (by omega) (by omega), (eq 0 (by omega)).trans a,
    (eq 1 (by omega)).trans b, (eq 2 (by omega)).trans c, (eq 3 (by omega)).trans d,
    fun i hi => (eq (i+4) (by omega)).trans (f i hi)⟩

open SmallMachineBurst

/-- Exactly n+1 copies of 1110, then an even entrance, at every
sufficiently large odd width. The constructed walk remains negative. -/
theorem repeat_at_width (r n : Nat) (large : 3+10*index (4*n)<r) :
    let Q := 2^(2*r+1)
    let x := X (index (4*n))
    Path Q 0 x (-(r : Int)-2) ∧
      ∃ y<Q, Bursts Q x y (n+1) ∧ y%2=0 ∧
        Path Q 0 y (-(r : Int)-2+((n+1 : Nat) : Int)) ∧
        -(r : Int)-2+((n+1 : Nat) : Int)<0 := by
  let s := index (4*n)
  have hl : 3+10*s<r := large
  have : 4*n<s := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (growth _).1
  have room' : 4*(n+1)<2*r+1 := by omega
  have pk : K s < 2*r+1 := by unfold K; omega
  have p := placed (s:=s) (by omega) hl
  obtain ⟨lt,lt'⟩ := strict_gap (4*n)
  have lx : X s < 2^(2*r+1) := Nat.lt_trans (Nat.lt_trans lt lt')
    (Nat.pow_lt_pow_right (by decide) pk)
  have ex := exact_X (4*n)
  rw [← Nat.mul_succ] at ex
  obtain ⟨y,ly,b,ey⟩ := burst lx room' ex
  exact ⟨p,y,ly,b,ey,p.append b.path,by omega⟩

end SmallMachinePlace
