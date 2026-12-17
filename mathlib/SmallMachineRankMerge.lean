import SmallMachineRankShadow
import SmallMachineRankDelay
import Mathlib.Tactic.Ring

/-!
# A single high extension merging a finite family under the 3x−1 rule

After reading a low prefix, the endpoint as a function of the remaining
input b has form m + 3^s b. We append one common bit at a time. The
exponent changes on odd ticks, so equality of both coefficients persists
under further extensions. The construction uses only parity and division
by two, including when the low prefix is zero.
-/

namespace SmallMachineRank.Basin

private theorem odd_pow (s : ℕ) : 3^s % 2 = 1 := by
  rw [Nat.pow_mod]
  simp

private theorem steer (m s target : ℕ) (ht : target < 2) :
    ∃ z : ℕ, z < 2 ∧ (m + 3^s*z) % 2 = target := by
  have := odd_pow s
  by_cases h : m % 2 = target
  · exact ⟨0,by decide,by simpa⟩
  exact ⟨1,by decide,by rw [Nat.mul_one]; omega⟩

private theorem halve {x : ℕ} (h : x % 2 = 0) : 2 * shadow x = x := by
  rw [shadow,if_pos h]
  omega

private theorem triple {x : ℕ} (h : x % 2 = 1) : 2 * shadow x + 1 = 3*x := by
  rw [shadow,if_neg (by omega)]
  omega

private theorem advance (m s z b : ℕ) :
    shadow (m + 3^s * (z + 2*b)) =
      shadow (m + 3^s*z) + 3^(s + (m + 3^s*z)%2)*b := by
  rw [show m + 3^s * (z + 2*b) = (m + 3^s*z) + 2*(3^s*b) by ring]
  rcases Nat.mod_two_eq_zero_or_one (m + 3^s*z) with h|h
  · rw [h,Nat.add_zero,shadow,shadow,if_pos h,if_pos (by omega)]
    omega
  · rw [h,Nat.pow_succ,Nat.mul_right_comm (3^s),shadow,shadow,
      if_neg (by omega),if_neg (by omega)]
    omega

private theorem mag_first (x k : ℕ) : mag x (k+1) = mag (shadow x) k := by
  unfold mag
  rw [Nat.add_comm,repeat_add]
  rfl

/-- One block u of k further bits works for every still unread b. -/
private def Merge (m s n t : ℕ) : Prop :=
  ∃ k u M r : ℕ, u < 2^k ∧ ∀ b : ℕ,
    mag (m + 3^s * (u + 2^k*b)) k = M + 3^r*b ∧
    mag (n + 3^t * (u + 2^k*b)) k = M + 3^r*b

private theorem swap {m s n t : ℕ} (h : Merge m s n t) : Merge n t m s := by
  obtain ⟨k,u,M,r,hu,eq⟩ := h
  exact ⟨k,u,M,r,hu,fun b => (eq b).symm⟩

private theorem append_bit {m s n t z : ℕ} (hz : z < 2)
    (h : Merge (shadow (m + 3^s*z)) (s + (m + 3^s*z)%2)
      (shadow (n + 3^t*z)) (t + (n + 3^t*z)%2)) : Merge m s n t := by
  obtain ⟨k,u,M,r,hu,eq⟩ := h
  refine ⟨k+1,z + 2*u,M,r,by rw [Nat.pow_succ]; omega,fun b => ?_⟩
  rw [show z + 2*u + 2^(k+1)*b = z + 2*(u + 2^k*b) by ring,
    mag_first,mag_first,advance,advance]
  exact eq b

/-- The counts differ by one. Steering the first side even halves
3*n - m until the second side is odd. That last step gives equal
counts and a gap smaller than d. -/
private theorem match_one {s d : ℕ}
    (done : ∀ x y, x ≤ y → y - x < d → Merge x (s+1) y (s+1))
    (g m n : ℕ) (eq : 3*n = m + g) (pos : 0 < g) (bound : g ≤ 2*d) :
    Merge m (s+1) n s := by
  induction g using Nat.strongRecOn generalizing m n with
  | ind g ih =>
    obtain ⟨z,hz,even⟩ := steer m (s+1) 0 (by decide)
    have lift : 3*(n + 3^s*z) = m + 3^(s+1)*z + g := by
      rw [Nat.mul_add,eq,Nat.pow_succ]
      ring
    have a := halve even
    apply append_bit hz
    rw [even,Nat.add_zero]
    rcases Nat.mod_two_eq_zero_or_one (n + 3^s*z) with h|h
    · have := halve h
      rw [h,Nat.add_zero]
      exact ih (g/2) (by omega) _ _ (by omega) (by omega) (by omega)
    · have := triple h
      rw [h]
      exact done _ _ (by omega) (by omega)

private theorem equal_counts (d m n s : ℕ) (le : m ≤ n) (gap : n-m = d) :
    Merge m s n s := by
  induction d using Nat.strongRecOn generalizing m n s with
  | ind d ih =>
    by_cases zero : d = 0
    · have : n = m := by omega
      subst n
      exact ⟨0,0,m,s,by decide,fun b => by simp [mag,Nat.repeat]⟩
    -- Force the larger input even. The smaller is odd iff the gap is.
    obtain ⟨z,hz,even⟩ := steer n s 0 (by decide)
    have := halve even
    apply append_bit hz
    rw [even,Nat.add_zero]
    rcases Nat.mod_two_eq_zero_or_one (m + 3^s*z) with h|h
    · have := halve h
      rw [h,Nat.add_zero]
      exact ih (d/2) (by omega) _ _ _ (by omega) (by omega)
    · have := triple h
      rw [h]
      exact match_one (d:=d) (fun x y l g => ih _ g x y _ l rfl)
        ((3*d+1)/2) _ _ (by omega) (by omega) (by omega)

/-- Appending a common bit preserves the discrepancy n - 3^d m
before the next tick. If nonzero, its absolute value g halves on
each pair of even steps. An odd tick of m closes one count gap. -/
private theorem reduce_gap {s d : ℕ} (done : ∀ x y, Merge x (s+1) y (s+d))
    (g m n : ℕ) (pos : 0 < g) (gap : n = 3^d*m + g ∨ 3^d*m = n + g) :
    Merge m s n (s+d) := by
  induction g using Nat.strongRecOn generalizing m n with
  | ind g ih =>
    obtain ⟨z,hz,even⟩ := steer n (s+d) 0 (by decide)
    have lift : 3^d*(m + 3^s*z) = 3^d*m + 3^(s+d)*z := by
      rw [Nat.pow_add]
      ring
    have a := halve even
    apply append_bit hz
    rw [even,Nat.add_zero]
    rcases Nat.mod_two_eq_zero_or_one (m + 3^s*z) with h|h
    · have scaled := congrArg (fun x => 3^d*x) (halve h)
      dsimp only at scaled
      rw [Nat.mul_left_comm (3^d) 2,lift] at scaled
      rw [h,Nat.add_zero]
      exact ih (g/2) (by omega) _ _ (by omega) (by omega)
    · rw [h]
      exact done _ _

private theorem ordered (d m n s : ℕ) : Merge m s n (s+d) := by
  induction d generalizing m n s with
  | zero =>
    rcases Nat.le_total m n with le|le
    · exact equal_counts _ _ _ _ le rfl
    · exact swap (equal_counts _ _ _ _ le rfl)
  | succ d ih =>
    have close (r x y : ℕ) : Merge x (r+1) y (r+(d+1)) := by
      rw [show r+(d+1) = r+1+d by omega]
      exact ih _ _ _
    by_cases eq : n = 3^(d+1)*m
    · -- A pair of odd ticks breaks zero discrepancy without changing d+1.
      obtain ⟨z,hz,odd⟩ := steer m s 1 (by decide)
      have lift : n + 3^(s+(d+1))*z = 3^(d+1)*(m + 3^s*z) := by
        rw [eq,Nat.pow_add]
        ring
      have both : (n + 3^(s+(d+1))*z) % 2 = 1 := by
        rw [lift,Nat.mul_mod,odd_pow,odd]
      have scaled := congrArg (fun x => 3^(d+1)*x) (triple odd)
      dsimp only at scaled
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (3^(d+1)) 2,
          Nat.mul_left_comm (3^(d+1)) 3,← lift] at scaled
      have := triple both
      have lower : 3 ≤ 3^(d+1) := Nat.pow_le_pow_right
        (by decide : 0 < 3) (by omega : 1 ≤ d+1)
      apply append_bit hz
      rw [odd,both,show s+(d+1)+1 = s+1+(d+1) by omega]
      exact reduce_gap (close (s+1)) (3^(d+1)/2) _ _ (by omega) (by omega)
    exact reduce_gap (close s) (n-3^(d+1)*m + (3^(d+1)*m-n)) _ _
      (by omega) (by omega)

private theorem pair (m s n t : ℕ) : Merge m s n t := by
  rcases Nat.le_total s t with le|le
  · simpa only [Nat.add_sub_of_le le] using ordered (t-s) m n s
  · simpa only [Nat.add_sub_of_le le] using swap (ordered (s-t) n m t)

/-- Unlike the positive-input lifting lemma, this includes prefix 0. -/
private theorem affine (x k : ℕ) :
    ∃ m s : ℕ, ∀ b : ℕ, mag (x + 2^k*b) k = m + 3^s*b := by
  induction k with
  | zero => exact ⟨x,0,fun b => by simp [mag,Nat.repeat]⟩
  | succ k ih =>
    obtain ⟨m,s,h⟩ := ih
    refine ⟨shadow m,s + m%2,fun b => ?_⟩
    rw [mag_succ,Nat.pow_succ,Nat.mul_assoc,h]
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.add_zero] using advance m s 0 b

private theorem all_prefixes (a n : ℕ) :
    ∃ k u M s : ℕ, u < 2^k ∧ ∀ i : ℕ, i < n → ∀ b : ℕ,
      mag (i + 2^a * (u + 2^k*b)) (a+k) = M + 3^s*b := by
  induction n with
  | zero => exact ⟨0,0,0,0,by decide,fun i h => by omega⟩
  | succ n ih =>
    obtain ⟨k,u,m,s,hu,old⟩ := ih
    obtain ⟨v,t,new⟩ := affine (n + 2^a*u) (a+k)
    obtain ⟨l,w,M,r,hw,merged⟩ := pair m s v t
    have small : u + 2^k*w < 2^(k+l) := by
      have h := Nat.mul_le_mul_left (2^k) (show w+1 ≤ 2^l from hw)
      rw [Nat.mul_succ,← Nat.pow_add] at h
      omega
    refine ⟨k+l,u + 2^k*w,M,r,small,fun i hi b => ?_⟩
    rw [show u + 2^k*w + 2^(k+l)*b = u + 2^k*(w + 2^l*b) by ring,
        ← Nat.add_assoc a k l,mag,repeat_add]
    by_cases last : i = n
    · subst i
      rw [show n + 2^a * (u + 2^k * (w + 2^l*b)) =
        n + 2^a*u + 2^(a+k) * (w + 2^l*b) by ring]
      unfold mag at new
      rw [new]
      exact (merged b).2
    unfold mag at old
    rw [old i (by omega)]
    exact (merged b).1

/-- Every a-bit prefix can be extended by one common block so the
endpoints coincide as affine functions of the remaining high part.
One final odd tick ensures a unit constant term modulo three. -/
theorem common (a : ℕ) :
    ∃ K u M s : ℕ, a ≤ K ∧ u < 2^(K-a) ∧ (s = 0 ∨ M % 3 ≠ 0) ∧
      ∀ i : ℕ, i < 2^a → ∀ b : ℕ,
        mag (i + 2^a * (u + 2^(K-a) * b)) K = M + 3^s * b := by
  obtain ⟨k,u,m,s,hu,all⟩ := all_prefixes a (2^a)
  obtain ⟨z,hz,odd⟩ := steer m s 1 (by decide)
  refine ⟨a+k+1,u + 2^k*z,shadow (m + 3^s*z),s+1,by omega,?_,?_,fun i hi b => ?_⟩
  · have h := Nat.mul_le_mul_left (2^k) (show z+1 ≤ 2 from hz)
    rw [Nat.mul_succ] at h
    rw [show a+k+1-a = k+1 by omega,Nat.pow_succ]
    omega
  · exact Or.inr (by have := triple odd; omega)
  · rw [mag_succ,show a+k+1-a = k+1 by omega,
        show u + 2^k*z + 2^(k+1)*b = u + 2^k*(z + 2*b) by ring,
        all i hi,advance,odd]

end SmallMachineRank.Basin
