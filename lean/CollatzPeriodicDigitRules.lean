import CollatzPeriodicCenters

/-! Symbolic register comparisons for mixed binary/ternary changes of spelling.
The shift of an appended digit is its digit value times the common denominator. -/

namespace CollatzPeriodicDigitRules

structure Registers where
  value : Nat → Nat
  budget : Nat

def bit (shift : Nat) (x : Registers) : Registers where
  value j := if (j+shift)%2 = 0 then x.value ((j+shift)/2)+1 else 0
  budget := x.budget+1

def trit (shift : Nat) (x : Registers) : Registers where
  value j := if (j+shift)%3 = 0 then x.value ((j+shift)/3) else x.budget
  budget := x.budget+2

/-- All six radix swaps hold for arbitrary initial registers. The only
hypothesis needed on the four shifts is the arithmetic equality of the
two digit strings. -/
theorem swap (b t q r : Nat) (same : 3*b+t=2*q+r) (x : Registers) (j : Nat) :
    (bit r (trit q x)).value j ≤ (trit t (bit b x)).value j := by
  simp only [bit, trit]
  split <;> rename_i hr
  · split <;> rename_i hq <;> split <;> rename_i ht
    · split <;> rename_i hb
      · have equal : ((j+r)/2+q)/3 = ((j+t)/3+b)/2 := by omega
        rw [equal]; exact Nat.le_refl _
      · omega
    · omega
    · omega
    · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem swap_budget (b t q r : Nat) (x : Registers) :
    (bit r (trit q x)).budget = (trit t (bit b x)).budget := by
  simp [bit, trit]

/-- If the two boundary spellings read a common source register, the three
bits contribute exactly three and the two trits contribute zero. Here the
repeated input bit has shift `b` and each output trit has shift `2*b`. -/
theorem boundary (b c c' j : Nat) (bin : 8*j=c+7*b) (ter : 9*j=c'+8*b)
    (x : Registers) :
    (bit b (bit b (bit b x))).value c = (trit (2*b) (trit (2*b) x)).value c' + 3 := by
  simp only [bit, trit]
  repeat split <;> try omega
  have same : (((c+b)/2+b)/2+b)/2 = ((c'+2*b)/3+2*b)/3 := by omega
  rw [same]

/-- All cyclic phases of every nonempty Boolean period pass the strict
boundary comparison using its explicit finite center coordinates. -/
theorem periodic_boundary (e : Nat) (es : List Nat) (bits : ∀ z ∈ e::es, z ≤ 1)
    (x : Registers) :
    let b := CollatzPeriodicCenters.denominator (es.length+1)*e
    let c := CollatzPeriodicCenters.center (e::es)
    let c' := CollatzPeriodicCenters.center (es++[e])
    (bit b (bit b (bit b x))).value c =
      (trit (2*b) (trit (2*b) x)).value c' + 3 := by
  obtain ⟨j, _, h, h'⟩ := CollatzPeriodicCenters.common_register e es bits
  exact boundary _ _ _ j h h' x

def twos (n : Nat) : Nat :=
  if h : 0 < n ∧ n%2 = 0 then twos (n/2)+1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self h.1 (by decide)

private theorem twos_le (n : Nat) : twos n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [twos]; split
    · rename_i h
      have bound := ih (n/2) (Nat.div_lt_self h.1 (by decide))
      omega
    · exact Nat.zero_le _

private theorem three_twos (n : Nat) (h : 0<n) : twos (3*n) = twos n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [twos.eq_def (3*n), twos.eq_def n]
    by_cases ev : n%2=0
    · rw [dif_pos (by constructor <;> omega), dif_pos ⟨h, ev⟩]
      rw [show 3*n/2 = 3*(n/2) by omega]
      exact congrArg (·+1) (ih (n/2) (Nat.div_lt_self h (by decide)) (by omega))
    · rw [dif_neg (by omega), dif_neg (by omega)]

/-- Registers initialized on a positive numeric prefix of scaled value
`a` give exact valuations after any binary digit. -/
private theorem bit_exact (a b : Nat) (ha : 0<a) (x : Registers)
    (exactAt : ∀ z, x.value z = twos (a+z)) (j : Nat) :
    (bit b x).value j = twos (2*a+b+j) := by
  simp only [bit]
  rw [twos.eq_def (2*a+b+j)]
  split <;> rename_i hj
  · rw [dif_pos (by constructor <;> omega), exactAt]
    rw [show (2*a+b+j)/2=a+(j+b)/2 by omega]
  · rw [dif_neg (by omega)]

/-- Initialize the leading 1. This deliberately generous budget bounds all
ternary-to-binary leading conversions for every retained index up to D. -/
def leading (D : Nat) : Registers where
  value j := twos (D+j)
  budget := 6*D

private theorem trit_bound (D t j : Nat) (pos : 0<D) (ht : t ≤ 2*D) (hj : j ≤ D) :
    twos (3*D+t+j) ≤ (trit t (leading D)).value j := by
  simp only [trit, leading]
  split <;> rename_i valid
  · have eq : 3*D+t+j = 3*(D+(j+t)/3) := by omega
    rw [eq, three_twos _ (by omega)]
    exact Nat.le_refl _
  · have := twos_le (3*D+t+j); omega

theorem leading_conversions (D j : Nat) (pos : 0<D) (hj : j≤D) :
    let c := leading D
    (bit D c).value j ≤ (trit 0 c).value j ∧
    (bit 0 (bit 0 c)).value j ≤ (trit D c).value j ∧
    (bit D (bit 0 c)).value j ≤ (trit (2*D) c).value j := by
  dsimp only
  have one := bit_exact D D pos (leading D) (fun _ => rfl) j
  have two := bit_exact (2*D+0) 0 (by omega) (bit 0 (leading D))
    (bit_exact D 0 pos (leading D) (fun _ => rfl)) j
  have three := bit_exact (2*D+0) D (by omega) (bit 0 (leading D))
    (bit_exact D 0 pos (leading D) (fun _ => rfl)) j
  rw [one, two, three, show 2*D+D+j = 3*D+0+j by omega,
    show 2*(2*D+0)+0+j = 3*D+D+j by omega,
    show 2*(2*D+0)+D+j = 3*D+2*D+j by omega]
  exact ⟨trit_bound D 0 j pos (by omega) hj, trit_bound D D j pos (by omega) hj,
    trit_bound D (2*D) j pos (by omega) hj⟩

/-- The unbounded function notation used above abbreviates an actual finite
register vector. Every source read by either digit lies in `0,…,D`. -/
theorem finite_sources (D j b t : Nat) (hj : j≤D) (hb : b≤D) (ht : t≤2*D) :
    (j+b)/2 ≤ D ∧ (j+t)/3 ≤ D := by omega

theorem leading_budgets (D : Nat) :
    let c := leading D
    (bit D c).budget ≤ (trit 0 c).budget ∧
    (bit 0 (bit 0 c)).budget ≤ (trit D c).budget ∧
    (bit D (bit 0 c)).budget ≤ (trit (2*D) c).budget := by
  simp [bit, trit]

/-- Multiplying the usual radix swap equality by the common denominator
supplies the shifts in the register comparison. -/
theorem digit_swap (D b t q r : Nat) (digits : 3*b+t=2*q+r)
    (x : Registers) (j : Nat) :
    (bit (D*r) (trit (D*q) x)).value j ≤ (trit (D*t) (bit (D*b) x)).value j := by
  apply swap
  have scaled := congrArg (D*·) digits
  change D*(3*b+t) = D*(2*q+r) at scaled
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm D 3, Nat.mul_left_comm D 2] at scaled
  exact scaled

/-- A single phase center of this form cannot allow *both* next labels for
an odd denominator, even when the successor centers may differ. -/
theorem branching_impossible (D c a b : Nat) (odd : D%2=1) :
    ¬ (9*c=8*a ∧ 9*c=D+8*b) := by omega

end CollatzPeriodicDigitRules
