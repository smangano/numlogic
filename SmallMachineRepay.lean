import SmallMachineZero

/-!
# Returning from a positive endpoint

The score is measured at the end of the walk. A return can visit zero
before it ends. A positive closed walk pays any finite loss on a connector.
A separate certificate below checks direct returns, using no extra laps.
-/

namespace SmallMachineRepay
open SmallMachineReturns SmallMachineZero SmallMachinePairCarry

variable {Q y x : Nat} {u v : Int}

def Profitable (Q : Nat) : Prop := ∃ w : Int, 0 < w ∧ Path Q 0 0 w

def Home (Q y : Nat) : Prop := ∃ w : Int, Path Q y 0 w

def Affordable (Q y : Nat) (credit : Int) : Prop :=
  ∃ w : Int, Path Q y 0 w ∧ 0 < credit+w

/-- The order of the two connectors matters. The loop must be accessible
from zero and must have a route back to zero. -/
def ComponentGain (Q : Nat) : Prop :=
  ∃ z a b g, Path Q 0 z a ∧ Path Q z 0 b ∧ Path Q z z g ∧ 0<g

theorem amplify {g : Int} (into : Path Q 0 x u) (back : Path Q x 0 v)
    (loop : Path Q x x g) (hg : 0<g) (budget : Int) :
    ∃ w : Int, Path Q 0 0 w ∧ budget<w := by
  let n := (budget-u-v).toNat + 1
  have enough : budget-u-v < (n : Int) := by unfold n; omega
  have grow := Int.mul_le_mul_of_nonneg_left (show 1≤g by omega)
    (show (0 : Int) ≤ n by omega)
  rw [Int.mul_one] at grow
  exact ⟨_,(into.append (loop.copies n)).append back,by omega⟩

theorem component_iff : ComponentGain Q ↔ Profitable Q := by
  constructor
  · rintro ⟨z,a,b,g,p,q,r,h⟩
    obtain ⟨_,t,l⟩ := amplify p q r h 0
    exact ⟨_,l,t⟩
  · rintro ⟨g,h,p⟩
    exact ⟨0,0,0,g,.nil 0,.nil 0,p,h⟩

theorem split (p : Path Q 0 y u) :
    Affordable Q y u ↔ Home Q y ∧ ComponentGain Q := by
  constructor
  · rintro ⟨v,q,h⟩
    exact ⟨⟨_,q⟩,component_iff.mpr ⟨_,h,p.append q⟩⟩
  · rintro ⟨⟨v,q⟩,z,a,b,g,into,back,loop,h⟩
    obtain ⟨_,t,l⟩ := amplify into back loop h (-u-v)
    exact ⟨_,q.append t,by omega⟩

/-- Affordability of one endpoint suffices for all the balanced blocks
in the original low-graph reduction. -/
theorem blocks_of_affordable {k : Nat} (hk : 2≤k) (p : Path (2^k) 0 y u)
    (h : Affordable (2^k) y u) : ∃ m₀, ∀ m≥m₀, TwoBlocks (2^k) m := by
  obtain ⟨_,q,l⟩ := h
  exact positive_suffices hk (p.append q) l

/-- Credit at every pair boundary, including both ends, stays at or
above floor. The last argument is the running credit at the start. -/
inductive Protected (Q : Nat) (floor : Int) : Nat → Int → Prop
  | stop {b : Int} (ok : floor≤b) : Protected Q floor 0 b
  | step {z a : Nat} {b : Int} (ok : floor≤b) (lt : z<Q) (bit : a<2)
      (guard : a≠0 ∨ delta Q z=false)
      (rest : Protected Q floor (nextLow Q (nextLow Q z a) 0)
        (b+weight z (nextLow Q z a))) : Protected Q floor z b

theorem Protected.initial {f b : Int} (h : Protected Q f y b) : f≤b := by
  cases h <;> assumption

def funded (Q : Nat) (f : Int) : List Nat → Nat → Int → Bool
  | [], z, b => decide (z=0 ∧ f≤b)
  | a::rest, z, b =>
    let m := nextLow Q z a
    decide (f≤b ∧ z<Q ∧ a<2 ∧ (a≠0 ∨ delta Q z=false)) &&
      funded Q f rest (nextLow Q m 0) (b+weight z m)

theorem protected_of_funded {f b : Int} {word : List Nat}
    (h : funded Q f word y b=true) : Protected Q f y b := by
  induction word generalizing y b with
  | nil =>
    simp only [funded,decide_eq_true_eq] at h
    rw [h.1]
    exact .stop h.2
  | cons a rest ih =>
    simp only [funded,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨ok,lt,bit,g⟩,e⟩ := h
    exact .step ok lt bit g (ih e)

/-- A certificate records both the original open walk and a replacement
of its last floor(k/2) controls, followed by a direct closing word. -/
structure Certificate where
  k : Nat
  stem : List Nat
  original : List Nat
  replacement : List Nat
  closing : List Nat
  oldEnd : Nat
  newEnd : Nat
  credit : Int
  gain : Int

def valid (c : Certificate) : Bool :=
  decide (5≤c.k ∧ c.original.length=c.k/2 ∧ c.replacement.length=c.k/2 ∧
    0<c.credit ∧ 0≤c.gain) &&
  check (2^c.k) (c.stem ++ c.original) 0 c.oldEnd c.credit &&
  check (2^c.k) (c.stem ++ c.replacement) 0 c.newEnd c.credit &&
  check (2^c.k) c.closing c.newEnd 0 c.gain

theorem direct {c : Certificate} (h : valid c=true) :
    0<c.credit ∧ 0≤c.gain ∧ Path (2^c.k) 0 c.oldEnd c.credit ∧
    Path (2^c.k) 0 c.newEnd c.credit ∧ Path (2^c.k) c.newEnd 0 c.gain ∧
    Affordable (2^c.k) c.newEnd c.credit ∧ Profitable (2^c.k) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_,_,_,a,b⟩,p⟩,q⟩,r⟩ := h
  have u := certified q
  have v := certified r
  exact ⟨a,b,certified p,u,v,⟨_,v,by omega⟩,⟨_,by omega,u.append v⟩⟩

end SmallMachineRepay
