import SmallMachinePlace

/-!
# Prescribing a linear number of input parities at a fixed switch

At odd width k=2r+1, write r digits of X in base four using just 0 and
1. The state 2X reached from zero can realize every word on the r
odd-indexed ticks of the next 2r ticks. The other ticks are then forced.
Alternatively, place exactly one 1 in each adjacent pair of digit slots.
This controls the input parity at one out of every four ticks.
-/

namespace SmallMachineAlternating
open SmallMachinePlace SmallMachineProgram SmallMachineReturns

variable {r m x y : Nat}

/-- Changing digit j flips the parity at tick 2j+1 and leaves all
earlier parities alone, for any values already in lower slots. -/
theorem bump (x j : Nat) :
    (∀ t<2*j+1, bit (2*x) t = bit (2*(x+4^j)) t) ∧
      bit (2*x) (2*j+1) + bit (2*(x+4^j)) (2*j+1) = 1 := by
  apply first_difference (b:=0)
  rw [Nat.pow_succ',Nat.pow_mul,show (2:Nat)^2=4 by decide]
  omega

/-- One digit slot per requested bit, least significant first. -/
def encode (w : Nat → Fin 2) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let x := encode w i
    if bit (2*x) (2*i+1) = (w i).val then x else x+4^i

theorem encode_digits (w : Nat → Fin 2) (r : Nat) :
    Digits r (encode w r) ∧
      ∀ i<r, bit (2*encode w r) (2*i+1) = (w i).val := by
  induction r with
  | zero => exact ⟨.empty,by intros; omega⟩
  | succ r ih =>
    obtain ⟨lo,flip⟩ := bump (encode w r) r
    rw [encode]
    split
    · refine ⟨ih.1.pad (by omega),fun i hi => ?_⟩
      by_cases h : i=r
      · subst i; assumption
      · exact ih.2 _ (by omega)
    · refine ⟨by simpa using Digits.add 1 (by decide) ih.1,fun i hi => ?_⟩
      by_cases h : i=r
      · subst i
        have := (w r).isLt
        omega
      · rw [← lo _ (by omega)]
        exact ih.2 _ (by omega)

theorem place (digits : Digits r x) :
    2*x < 2^(2*r+1) ∧ Path (2^(2*r+1)) 0 (2*x) (-(r : Int)) := by
  obtain ⟨lt,path⟩ := write_digits digits (b:=2) (by decide)
  rw [Nat.pow_succ,Nat.pow_mul,Nat.mul_comm 2 x]
  exact ⟨by change x*2 < 4^r*2; omega,path⟩

/-- No delay after the first r all-even pairs. Read the second tick
of each of the next r pairs under constant control 1. -/
theorem universal (r : Nat) (w : Nat → Fin 2) :
    let x := 2*encode w r
    x < 2^(2*r+1) ∧ Path (2^(2*r+1)) 0 x (-(r : Int)) ∧
      ∀ i<r, actual (2*r+1) x 1 (2*i+1)=(w i).val := by
  obtain ⟨digits,hit⟩ := encode_digits w r
  obtain ⟨lt,path⟩ := place digits
  exact ⟨lt,path,fun i hi => (actual_bit 1 (by omega) rfl).trans (hit i hi)⟩

/-- Fixed budget. For each j<m choose exactly one of slots 2j and 2j+1. -/
inductive OneEach : Nat → Nat → Prop
  | empty : OneEach 0 0
  | low {m x : Nat} (prev : OneEach m x) : OneEach (m+1) (x+4^(2*m))
  | high {m x : Nat} (prev : OneEach m x) : OneEach (m+1) (x+4^(2*m+1))

theorem OneEach.digits (w : OneEach m x) : Digits (2*m) x := by
  induction w with
  | empty => exact .empty
  | @low m x _ ih =>
    rw [Nat.mul_succ]
    apply Digits.pad (h:=2*m+1) _ (by omega)
    simpa using Digits.add 1 (by decide) ih
  | @high m x _ ih =>
    rw [Nat.mul_succ]
    simpa using Digits.add 1 (by decide) (ih.pad (r:=2*m+1) (by omega))

/-- If the desired bit is already present, park the 1 in the higher
slot. Otherwise put it in the lower slot to flip that bit. -/
def move (w : Nat → Fin 2) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let x := move w i
    if bit (2*x) (4*i+1) = (w i).val then x+4^(2*i+1) else x+4^(2*i)

theorem move_digits (w : Nat → Fin 2) (m : Nat) :
    OneEach m (move w m) ∧
      ∀ i<m, bit (2*move w m) (4*i+1)=(w i).val := by
  induction m with
  | zero => exact ⟨.empty,by intros; omega⟩
  | succ m ih =>
    obtain ⟨lo,flip⟩ := bump (move w m) (2*m)
    rw [show 2*(2*m)+1=4*m+1 by omega] at lo flip
    rw [move]
    split
    · refine ⟨.high ih.1, fun i hi => ?_⟩
      rw [← (bump (move w m) (2*m+1)).1 _ (by omega)]
      by_cases h : i=m
      · subst i; assumption
      · exact ih.2 _ (by omega)
    · refine ⟨.low ih.1,fun i hi => ?_⟩
      by_cases h : i=m
      · subst i
        have := (w m).isLt
        omega
      · rw [← lo _ (by omega)]
        exact ih.2 _ (by omega)

theorem movable (size : 2*m ≤ r) (w : Nat → Fin 2) :
    let x := 2*move w m
    OneEach m (move w m) ∧ x < 2^(2*r+1) ∧ Path (2^(2*r+1)) 0 x (-(r : Int)) ∧
      ∀ i<m, actual (2*r+1) x 1 (4*i+1)=(w i).val := by
  obtain ⟨digits,hit⟩ := move_digits w m
  obtain ⟨lt,path⟩ := place (digits.digits.pad size)
  exact ⟨digits,lt,path,fun i hi => (actual_bit 1 (by omega) rfl).trans (hit i hi)⟩

/-- Distinct written values first differ at an odd-indexed tick. -/
theorem first_odd (dx : Digits r x) (dy : Digits r y) (ne : x≠y) :
    ∃ j<r, (∀ t<2*j+1, bit (2*x) t = bit (2*y) t) ∧
      bit (2*x) (2*j+1)+bit (2*y) (2*j+1)=1 := by
  induction dx generalizing y with
  | empty => cases dy; contradiction
  | @add r x a ha prev ih =>
    cases dy with
    | @add _ y b hb pre =>
      by_cases h : x=y
      · subst y
        refine ⟨r,by omega,?_⟩
        rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
          rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;>
          simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero] at *
        · contradiction
        · exact bump x r
        · exact ⟨fun t ht => ((bump x r).1 t ht).symm, by rw [Nat.add_comm]; exact (bump x r).2⟩
        · contradiction
      · obtain ⟨j,hj,earlier,change⟩ := ih pre h
        have keep (v d t : Nat) (hd : d<2) (ht : t<2*r+1) :
            bit (2*(v+4^r*d)) t = bit (2*v) t := by
          rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
          · simp
          · simpa using ((bump v r).1 t ht).symm
        refine ⟨j,by omega,fun t ht => ?_,?_⟩
        · rw [keep x a t ha (by omega),keep y b t hb (by omega)]
          exact earlier t ht
        · rw [keep x a _ ha (by omega),keep y b _ hb (by omega)]
          exact change

/-- Reading the second ticks through pair m-1 determines every tick
through the first tick of pair m. No extra choices remain there. -/
theorem forced (dx : Digits r x) (dy : Digits r y)
    (same : ∀ i<m, actual (2*r+1) (2*x) 1 (2*i+1) = actual (2*r+1) (2*y) 1 (2*i+1)) :
    ∀ t≤2*m, actual (2*r+1) (2*x) 1 t = actual (2*r+1) (2*y) 1 t := by
  by_cases h : x=y
  · subst y; simp
  obtain ⟨j,hj,early,change⟩ := first_odd dx dy h
  have common (t : Nat) (small : t<2*r+1) (v : Nat) :
      actual (2*r+1) (2*v) 1 t=bit (2*v) t := actual_bit 1 small rfl
  have late : m≤j := by
    apply Nat.le_of_not_lt
    intro e
    have eq := same j (by omega)
    rw [common _ (by omega),common _ (by omega)] at eq
    omega
  intro t ht
  rw [common _ (by omega),common _ (by omega)]
  exact early t (by omega)

theorem unique (digits : Digits r x) (w : Nat → Fin 2)
    (hit : ∀ i<r, actual (2*r+1) (2*x) 1 (2*i+1)=(w i).val) :
    x = encode w r := by
  by_cases ne : x = encode w r
  · exact ne
  obtain ⟨d,hit'⟩ := encode_digits w r
  obtain ⟨j,hj,_,change⟩ := first_odd digits d ne
  have eq := (actual_bit (k:=2*r+1) (x:=2*x) (y:=2*x) (t:=2*j+1) 1 (by omega) rfl).symm.trans
    (hit j hj)
  rw [eq,hit' j hj] at change
  omega

end SmallMachineAlternating
