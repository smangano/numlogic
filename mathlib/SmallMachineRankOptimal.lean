import SmallMachineRankEntropy
import SmallMachineRankWeights
import SmallMachineRankLogWeight
import SmallMachineRankRates

/-!
# Optimal exponential rate of the failure count

The endpoint is stated with arbitrary positive error. In base two,
every sufficiently late band contains a width reaching the lower
rate, and a single two-state comparison attains the upper rate at
all sufficiently large widths.
-/
namespace SmallMachineRank.Entropy
open Real Low

/-- The natural logarithm of the threshold binomial coefficient differs
from n times the entropy by at most a logarithmic term. -/
theorem choose_log (n : ℕ) :
    (n:ℝ)*entropy ≤ log (n.choose (threshold n) : ℝ) + 4*log ((n:ℝ)+2) ∧
    log (n.choose (threshold n) : ℝ) ≤ (n:ℝ)*entropy := by
  obtain ⟨a,b⟩ := threshold_log n
  obtain ⟨u,v⟩ := near_mode freq_pos freq_lt freq_gt.le (threshold_le n) a b
  have cp : 0 < (n.choose (threshold n) : ℝ) := by exact_mod_cast Nat.choose_pos (threshold_le n)
  have wp : 0 < freq^(threshold n)*(1-freq)^(n-threshold n) :=
    mul_pos (pow_pos freq_pos _) (pow_pos (sub_pos.mpr freq_lt) _)
  have h := log_nonneg v
  rw [log_mul (by positivity) (mul_pos wp cp).ne',log_pow,log_mul wp.ne' cp.ne'] at h
  have g := log_le_log (mul_pos wp cp) u
  rw [log_one,log_mul wp.ne' cp.ne'] at g
  obtain ⟨left,right⟩ := log_weight n
  have l₁ := log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ (n:ℝ)+2 by simp)
  have l₂ := log_le_log (by positivity : 0 < (n:ℝ)+1) (show (n:ℝ)+1 ≤ n+2 by linarith)
  norm_num at h
  constructor <;> linarith

private theorem log_lower {n d f : ℕ} (h : n.choose (threshold n) ≤ n^d*f) :
    (n:ℝ)*entropy ≤ log (1+(f:ℝ)) + ((d+4:ℕ):ℝ)*log ((n:ℝ)+2) := by
  have cp : 0 < (n.choose (threshold n) : ℝ) := by exact_mod_cast Nat.choose_pos (threshold_le n)
  have g : (n.choose (threshold n) : ℝ) ≤ ((n:ℝ)+2)^d*(1+f) := by
    calc
      _ ≤ (n:ℝ)^d*f := by exact_mod_cast h
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) (by simp) _) (by simp)
        (by positivity) (by positivity)
  have cmp := log_le_log cp g
  rw [log_mul (by positivity) (by positivity),log_pow] at cmp
  push_cast
  linarith [(choose_log n).1]

private theorem log_upper (cut n : ℕ) :
    log (1+((failures Numeric.R cut n).card:ℝ)) ≤ (n:ℝ)*entropy + (3:ℝ)*log ((n:ℝ)+2) := by
  have cp := Nat.choose_pos (threshold_le n)
  have u : 1 + (failures Numeric.R cut n).card ≤ 8*n.choose (threshold n) := by
    have := numeric_failures cut n
    omega
  have pos : 0 < (n.choose (threshold n) : ℝ) := by exact_mod_cast cp
  have g := log_le_log (by positivity : 0 < 1+((failures Numeric.R cut n).card:ℝ))
    (show 1+((failures Numeric.R cut n).card:ℝ) ≤ 8*(n.choose (threshold n):ℝ)
      by exact_mod_cast u)
  rw [show (8:ℝ) = 2^3 by norm_num,log_mul (by positivity) pos.ne',log_pow] at g
  have l := log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ (n:ℝ)+2 by simp)
  norm_num at g
  linarith [(choose_log n).2]

/-- Binary entropy at log₃ 2, in bits. -/
noncomputable def exponent : ℝ := entropy / log 2

/-- Logarithm in base two of one plus the number of failures. -/
noncomputable def score (R : Rel) (cut n : ℕ) : ℝ :=
  log (1+((failures R cut n).card:ℝ)) / log 2

theorem lower_exponent {R : Rel} (reg : Regular R) (tr : Trans R)
    (wf : WellFounded (Edge R)) (cut : ℕ) :
    ∃ C : ℕ, ∀ ε : ℝ, 0 < ε → ∃ U : ℕ, ∀ T ≥ U, ∃ n : ℕ,
      T ≤ n ∧ n ≤ T+C ∧ (n:ℝ)*(exponent-ε) ≤ score R cut n := by
  obtain ⟨q,D,ok⟩ := reg
  obtain ⟨C,d,T₀,many⟩ := lower q D R ok tr wf cut
  refine ⟨C,?_⟩
  intro ε pos
  have l := log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨U,bound⟩ := lower_rate (fun n => (failures R cut n).card) entropy C (d+4) T₀
    (fun T ht => by
      obtain ⟨n,lo,hi,h⟩ := many T ht
      exact ⟨n,lo,hi,log_lower h⟩) (ε*log 2) (mul_pos pos l)
  refine ⟨U,?_⟩
  intro T ht
  obtain ⟨n,lo,hi,h⟩ := bound T ht
  refine ⟨n,lo,hi,?_⟩
  unfold score exponent
  rw [le_div_iff₀ l,mul_assoc,sub_mul,div_mul_cancel₀ _ l.ne']
  exact h

theorem upper_exponent (cut : ℕ) (ε : ℝ) (pos : 0 < ε) :
    ∃ U : ℕ, ∀ n ≥ U, score Numeric.R cut n ≤ (n:ℝ)*(exponent+ε) := by
  have l := log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨U,bound⟩ := upper_rate (fun n => (failures Numeric.R cut n).card) entropy 3
    (fun n => by simpa using log_upper cut n) (ε*log 2) (mul_pos pos l)
  refine ⟨U,?_⟩
  intro n hn
  unfold score exponent
  rw [div_le_iff₀ l,mul_assoc,add_mul,div_mul_cancel₀ _ l.ne']
  exact bound n hn


/-- Upper exponents achievable by one fixed synchronous comparison of
canonical binary words with units bits aligned. -/
def Achievable (cut : ℕ) (r : ℝ) : Prop :=
  ∃ R : Rel, Regular R ∧ Trans R ∧ WellFounded (Edge R) ∧
    ∀ ε : ℝ, 0 < ε → ∃ U : ℕ, ∀ n ≥ U, score R cut n ≤ (n:ℝ)*(r+ε)

/-- The exponent is optimal, and attained by ordinary numerical order.
The set is ordered by the rate, so a smaller element would mean fewer
failures on the exponential scale. -/
theorem optimal (cut : ℕ) : IsLeast {r | Achievable cut r} exponent := by
  refine ⟨⟨Numeric.R,Numeric.regular,Numeric.trans,Numeric.wf,upper_exponent cut⟩,?_⟩
  rintro r ⟨R,reg,tr,wf,upper⟩
  by_contra! lt
  let ε := (exponent-r)/3
  have pos : 0 < ε := by unfold ε; linarith
  obtain ⟨U,bound⟩ := upper ε pos
  obtain ⟨C,many⟩ := lower_exponent reg tr wf cut
  obtain ⟨V,late⟩ := many ε pos
  obtain ⟨n,lo,_,h⟩ := late (U+V+1) (by omega)
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have cmp := le_of_mul_le_mul_left (h.trans (bound n (by omega))) np
  unfold ε at cmp
  linarith

end SmallMachineRank.Entropy
