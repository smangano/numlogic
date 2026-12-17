import SmallMachineRankChoose
import Mathlib.Data.Nat.Log

/-!
# Polynomial cost of the prescribed and shifted bits

The critical binomial coefficient grows by at most a factor of three
per extra bit. There are at most 17 J A log₂ T extra bits, plus a
fixed allowance for the guard, the first comparison and rounding.
Keep the fixed cost separate first, then absorb it into a uniform
power of the output width.
-/
namespace SmallMachineRank.Entropy

/-- Integer ceiling of 8k/5. The estimate uses 3^5 ≤ 2^8. -/
def binaryCost (k : ℕ) : ℕ := (8*k+4)/5

theorem binary_cost (k : ℕ) : 3^k ≤ 2^binaryCost k := by
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  calc
    _ = (3^5)^k := by rw [← Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
    _ ≤ (2^8)^k := Nat.pow_le_pow_left (by decide) k
    _ ≤ _ := by
      rw [← Nat.pow_mul,← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by unfold binaryCost; omega)

def fixedBits (J A B t₀ : ℕ) : ℕ := 17*(J*A)+19*B+17*t₀+16

def shiftCost (B t₀ : ℕ) : ℕ := (B+2*t₀+1)*t₀

/-- The exponent when retaining a fixed multiplier. -/
def windowDegree (J A : ℕ) : ℕ := binaryCost (17*(J*A))+1

/-- The exponent with no fixed multiplier, valid even at width two. -/
def lossDegree (J A B t₀ : ℕ) : ℕ :=
  windowDegree J A + (binaryCost (fixedBits J A B t₀) + Nat.clog 2 (shiftCost B t₀))

/-- Keep the contribution of the constant-width band separate from
the logarithmic cost of the free digits. -/
theorem width_loss {J A B t₀ N L W T n m : ℕ}
    (scale : L = J*(A*(Nat.log 2 T + 1))) (reserve : W = 16*(L+B+t₀+1))
    (lo : m+W ≤ N) (hi : N ≤ m+W+2*B) (left : N+L ≤ n+t₀)
    (right : n ≤ N+L+B+t₀) (late : t₀ ≤ L) :
    m ≤ n ∧ n-m ≤ 17*(J*A)*Nat.log 2 T + fixedBits J A B t₀ := by
  rw [← Nat.mul_assoc,Nat.mul_succ] at scale
  unfold fixedBits
  rw [Nat.mul_assoc 17]
  omega

/-- Paying three per extra bit costs only a power of n for a
logarithmic gap and an unchanged constant for the remaining bits. -/
theorem gap_cost {T n k c r : ℕ} (pos : 2 ≤ T) (le : T ≤ n)
    (gap : r ≤ k*Nat.log 2 T+c) : 3^r ≤ n^binaryCost k * 3^c := by
  have base : 2^Nat.log 2 T ≤ n := (Nat.pow_log_le_self 2 (by omega : T ≠ 0)).trans le
  apply (Nat.pow_le_pow_right (by decide : 0 < 3) gap).trans
  rw [Nat.pow_add,Nat.pow_mul]
  apply Nat.mul_le_mul_right
  apply (Nat.pow_le_pow_left (binary_cost k) (Nat.log 2 T)).trans
  rw [← Nat.pow_mul,Nat.mul_comm (binaryCost k),Nat.pow_mul]
  exact Nat.pow_le_pow_left base _

private theorem regroup (a b c d e : ℕ) :
    a*b*(c*(d*e)) ≤ a*c*(b*d)*e := le_of_eq (by ac_rfl)

/-- With an explicit multiplier the power of n depends only on J,A.
The fixed cost depends also on the guard and shift bounds. -/
theorem polynomial_loss_with_constant (J A B t₀ N L W T n m F : ℕ)
    (pos : 2 ≤ T) (le : T ≤ n)
    (scale : L = J*(A*(Nat.log 2 T + 1))) (reserve : W = 16*(L+B+t₀+1))
    (lo : m+W ≤ N) (hi : N ≤ m+W+2*B) (left : N+L ≤ n+t₀)
    (right : n ≤ N+L+B+t₀) (late : t₀ ≤ L)
    (count : m.choose (threshold m) ≤ m*((B+2*t₀+1)*t₀*F)) :
    n.choose (threshold n) ≤
      n^windowDegree J A * (3^fixedBits J A B t₀ * shiftCost B t₀) * F := by
  obtain ⟨mn,gap⟩ := width_loss scale reserve lo hi left right late
  apply (choose_bound mn).trans
  have small := count.trans (Nat.mul_le_mul_right _ mn)
  apply (Nat.mul_le_mul (gap_cost pos le gap) small).trans
  rw [windowDegree,Nat.pow_succ n]
  exact regroup _ _ _ _ _

theorem polynomial_loss_explicit (J A B t₀ N L W T n m F : ℕ)
    (pos : 2 ≤ T) (le : T ≤ n)
    (scale : L = J*(A*(Nat.log 2 T + 1))) (reserve : W = 16*(L+B+t₀+1))
    (lo : m+W ≤ N) (hi : N ≤ m+W+2*B) (left : N+L ≤ n+t₀)
    (right : n ≤ N+L+B+t₀) (late : t₀ ≤ L)
    (count : m.choose (threshold m) ≤ m*((B+2*t₀+1)*t₀*F)) :
    n.choose (threshold n) ≤ n^lossDegree J A B t₀ * F := by
  apply (polynomial_loss_with_constant J A B t₀ N L W T n m F pos le scale reserve
    lo hi left right late count).trans
  rw [lossDegree,Nat.pow_add,Nat.pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul
    ((binary_cost _).trans (Nat.pow_le_pow_left (pos.trans le) _))
    ((Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_left (pos.trans le) _))

theorem polynomial_loss (J A B t₀ : ℕ) :
    ∃ d : ℕ, ∀ N L W T n m F : ℕ, 2 ≤ T → T ≤ n →
      L = J*(A*(Nat.log 2 T + 1)) → W = 16*(L+B+t₀+1) →
      m+W ≤ N → N ≤ m+W+2*B → N+L ≤ n+t₀ → n ≤ N+L+B+t₀ → t₀ ≤ L →
      m.choose (threshold m) ≤ m*((B+2*t₀+1)*t₀*F) →
      n.choose (threshold n) ≤ n^d*F :=
  ⟨lossDegree J A B t₀,polynomial_loss_explicit J A B t₀⟩

end SmallMachineRank.Entropy
