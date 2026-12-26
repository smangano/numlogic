import SmallMachine1494PriceBarrier
import SmallMachine1494LongPeriod

/-!
# Maxima of additive prices on finite samples of 1494

Prices here are integer numerators, with common denominator three for
the bounded-coefficient test. Only the maximum must be bounded below.
The reader is exactly the one in SmallMachine1494PriceBarrier.
-/

namespace SmallMachine1494QPrice
open SmallMachineSlow SmallMachine1494Psi

/-- Charge every letter the same amount, and charge once at the end. -/
def byLength (terminal perLetter : Int) (item : Item) : Int :=
  match item.2 with
  | none => terminal
  | some _ => perLetter

theorem price_byLength (t a : Int) (w : List State) :
    price (byLength t a) w = t + a * (w.length : Int) := by
  suffices ∀ (r : Memory) (v : List State),
      cost (byLength t a) (readFrom r v) = t + a * (v.length : Int) from
    this ⟨[], 0, 0⟩ w
  intro r v
  unfold cost
  induction v generalizing r with
  | nil => simp [readFrom, byLength]
  | cons x xs ih =>
    simp only [readFrom, List.map_cons, List.sum_cons, ih, List.length_cons,
      Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
    change a + _ = _
    omega

def maxTwo (c : Nat) (w : List State) : Int :=
  max (price (byLength c (-1)) w) (price (byLength 0 0) w)

def maxThree (c : Nat) (w : List State) : Int :=
  max (price (byLength (c+42) (-2)) w) (maxTwo c w)

theorem two_eq (c : Nat) (w : List State) :
    maxTwo c w = max ((c : Int) - w.length) 0 := by
  simp [maxTwo, price_byLength, Int.sub_eq_add_neg]

theorem three_eq (c : Nat) (w : List State) :
    maxThree c w = max ((c : Int) + 42 - 2 * w.length) (max ((c : Int) - w.length) 0) := by
  rw [maxThree, price_byLength, two_eq]
  omega

theorem max_bounds (c : Nat) (w : List State) :
    0 ≤ maxTwo c w ∧ maxTwo c w ≤ c ∧
    0 ≤ maxThree c w ∧ maxThree c w ≤ (c : Int) + 42 := by
  rw [three_eq, two_eq]
  omega

theorem two_drop_iff {w : List State} (h : Period w) (c : Nat) :
    maxTwo c (orbit w 21) < maxTwo c w ↔ w.length < c := by
  rw [two_eq, two_eq, h.length]
  omega

theorem three_drop_iff {w : List State} (h : Period w) (c : Nat) (hc : 42 ≤ c) :
    maxThree c (orbit w 21) < maxThree c w ↔ w.length < c := by
  rw [three_eq, three_eq, h.length]
  omega

/-- Unit margin in the solver after dividing all charges by three. -/
theorem both_drop {w : List State} (h : Period w) {c : Nat} (len : w.length + 3 ≤ c) :
    maxTwo c (orbit w 21) + 3 ≤ maxTwo c w ∧
    maxThree c (orbit w 21) + 3 ≤ maxThree c w := by
  rw [three_eq, three_eq, two_eq, two_eq, h.length]
  omega

/-- One cutoff shared by the entire finite sample. Here the size of the
terminal charge may depend on the sample. -/
theorem finite_fit (sample : List (List State)) :
    ∃ c : Nat, ∀ w ∈ sample, Period w →
      maxTwo c (orbit w 21) + 3 ≤ maxTwo c w ∧
      maxThree c (orbit w 21) + 3 ≤ maxThree c w := by
  refine ⟨(sample.map List.length).sum + 3, ?_⟩
  intro w mem h
  apply both_drop h
  clear h
  induction sample with
  | nil => contradiction
  | cons a tail ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | inTail
    · omega
    · have := ih inTail
      omega

open SmallMachineGrowth SmallMachine1494Top

/-- At the fitted cutoff, a real input still satisfies the period guard. -/
theorem cutoff_failure (c : Nat) (hc : 42 ≤ c) :
    ∃ w, start 1494 (13576*2^(c-14)) (width (13576*2^(c-14))) ++ [0] = 0 :: w ∧
      Period w ∧ w.length = c ∧
      maxTwo c w = 0 ∧ maxTwo c (orbit w 21) = 0 ∧
      maxThree c w = 0 ∧ maxThree c (orbit w 21) = 0 := by
  obtain ⟨w, eq, len, h⟩ := real_period (c-14) (by omega)
  refine ⟨w, eq, h, by omega, ?_⟩
  rw [three_eq, three_eq, two_eq, two_eq, h.length]
  omega

/-- Even an arbitrary integer score of length alone cannot work uniformly.
Each comparison can come from a different input. -/
theorem no_length_price (f : Nat → Int) (L : Int)
    (lower : ∀ n, 35 ≤ n → L ≤ f n) :
    ¬ ∀ (x : Nat) (w : List State), start 1494 x (width x) ++ [0] = 0 :: w →
      Period w → f (orbit w 21).length < f w.length := by
  intro drop
  have bound (k : Nat) : f (35 + 3*k) + k ≤ f 35 := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨w, eq, len, p⟩ := real_period (21 + 3*k) (by omega)
      have d := drop _ w eq p
      rw [p.length, len, show 21 + 3*k + 14 = 35 + 3*k by omega,
        show 35 + 3*k + 3 = 35 + 3*(k+1) by omega] at d
      omega
  let k := (f 35 - L).toNat + 1
  have := bound k
  have := lower (35 + 3*k) (by omega)
  omega

end SmallMachine1494QPrice
