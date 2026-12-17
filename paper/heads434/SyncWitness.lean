import CollatzPowerPrefixes
import SmallMachineRankZeros
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orbit pairs differing by a prescribed multiple of high ones

For any required number of common top ones and any modulus D, a shortcut
orbit goes from a binary word to the same word extended by a positive
multiple of D ones at its high end. Both words are canonical. The whole
segment can be kept above any prescribed bound.

All approximations are integer inequalities. First choose a close ratio
3^s / 2^(s+2e) > 1 with D dividing e. An odd modulus then forces exact
agreement of the remaining low digits.
-/

namespace SmallMachineRank.SyncCover
open SmallMachineU.EnvelopeLower CollatzDescent CollatzRunDescent

/-- Control the error incurred by taking a fixed power of a ratio. -/
private lemma power_error (n C : ℕ) (hc : 0 < C) :
    ∃ K : ℕ, ∀ x y : ℕ, 0 < y → y ≤ x → K*x < (K+1)*y →
      C*x^n < (C+1)*y^n := by
  induction n generalizing C with
  | zero => exact ⟨1, fun x y _ _ _ => by simp⟩
  | succ n ih =>
    let A := 2*C+1
    obtain ⟨K,hK⟩ := ih A (by dsimp [A]; omega)
    refine ⟨K+A, ?_⟩
    intro x y hy le fine
    have cut (k : ℕ) (hk : k ≤ K+A) : k*x < (k+1)*y := by
      have h := Nat.mul_le_mul_left (K+A-k) le
      rw [Nat.sub_mul,Nat.sub_mul] at h
      have := Nat.mul_le_mul_right x hk
      have := Nat.mul_le_mul_right y hk
      rw [Nat.succ_mul] at fine ⊢
      omega
    have one := cut A (by omega)
    have prev := hK x y hy le (cut K (by omega))
    have bound : C*((A+1)*(A+1)) ≤ A*A*(C+1) := by
      dsimp [A]
      nlinarith
    apply Nat.lt_of_mul_lt_mul_left (a := A*A)
    calc
      _ = C * ((A*x^n)*(A*x)) := by rw [pow_succ]; ring
      _ < C * (((A+1)*y^n)*((A+1)*y)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt prev one) hc
      _ = C*((A+1)*(A+1)) * y^(n+1) := by rw [pow_succ]; ring
      _ ≤ _ := by rw [← Nat.mul_assoc (A*A)]; exact Nat.mul_le_mul_right _ bound

/-- The unscaled time m+d is the base-two logarithm of 6^m rounded
down. Start the search just after 6^m crosses 2^(N/D). Increasing
m by one changes m+d by at most three. -/
private lemma time_window (D N B : ℕ) (hD : 0 < D) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ m d : ℕ, M ≤ m → m ≤ M+B →
      2^d ≤ 3^m → 3^m < 2^(d+1) →
      N < (m+d)*D ∧ (m+d)*D ≤ N + 3*(B+2)*D := by
  have hit : ∃ j : ℕ, 2^(N/D) < 6^j := by
    refine ⟨N/D + 1, ?_⟩
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)).trans_le
      (Nat.pow_le_pow_left (by decide) _)
  let j := Nat.find hit
  have hj : 2^(N/D) < 6^j := Nat.find_spec hit
  have pos : 0 < j := by
    by_contra! le
    rw [show j = 0 by omega,pow_zero] at hj
    have := Nat.two_pow_pos (N/D)
    omega
  have prev : 6^(j-1) ≤ 2^(N/D) :=
    Nat.le_of_not_gt (Nat.find_min hit (show j-1 < j by omega))
  refine ⟨j+1, by omega, ?_⟩
  intro m d lo hi low high
  have a : 2^(m+d) ≤ 6^m := by
    rw [show (6:ℕ) = 2*3 by decide,mul_pow,pow_add]
    exact Nat.mul_le_mul_left _ low
  have b : 6^m < 2^(m+d+1) := by
    rw [show (6:ℕ) = 2*3 by decide,mul_pow, Nat.add_assoc, pow_add]
    exact Nat.mul_lt_mul_of_pos_left high (Nat.two_pow_pos _)
  constructor
  · apply (Nat.div_lt_iff_lt_mul hD).mp
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    apply Nat.lt_of_mul_lt_mul_right (a := 2)
    calc
      _ < 6^j*2 := Nat.mul_lt_mul_of_pos_right hj (by decide)
      _ ≤ 6^j*6 := Nat.mul_le_mul_left _ (by decide)
      _ = 6^(j+1) := (pow_succ _ _).symm
      _ ≤ 6^m := Nat.pow_le_pow_right (by decide) lo
      _ < 2^(m+d)*2 := by rwa [← pow_succ]
  · have cap : m+d ≤ N/D + 3*(B+2) := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      calc
        _ ≤ 6^m := a
        _ ≤ 6^(j-1+(B+2)) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 6^(j-1)*6^(B+2) := pow_add _ _ _
        _ ≤ 2^(N/D)*(2^3)^(B+2) :=
          Nat.mul_le_mul prev (Nat.pow_le_pow_left (by decide) _)
        _ = _ := by rw [← pow_mul,← pow_add]
    have bound := Nat.mul_le_mul_right D cap
    rw [Nat.add_mul (N/D)] at bound
    exact bound.trans (Nat.add_le_add_right (Nat.div_mul_le_self N D) _)

/-- Choose the odd and even run lengths. Taking the 2D-th power
forces the excess of the denominator exponent over s to be 2e. -/
private lemma runs (D C : ℕ) (hD : 0 < D) (hC : 0 < C) :
    ∃ W : ℕ, ∀ N : ℕ, ∃ s e : ℕ, N < s+e ∧ s+e ≤ N+W ∧ 0 < e ∧ D ∣ e ∧ D ∣ s ∧
      2^s*2^e*2^e < 3^s ∧ C*3^s < (C+1)*(2^s*2^e*2^e) := by
  obtain ⟨K,hK⟩ := power_error (2*D) C hC
  obtain ⟨B,frequent⟩ := CollatzPowerPrefixes.prefix_bounded_gaps (2^K) (Nat.two_pow_pos K)
  refine ⟨3*(B+2)*D, ?_⟩
  intro N
  obtain ⟨M,hM,window⟩ := time_window D N B hD
  obtain ⟨m,u,mlo,mhi,hu,eq⟩ := frequent M
  have hm : 2 ≤ m := hM.trans mlo
  let d := K + (u+1)
  have lo : 2^d ≤ 3^m := by
    unfold d
    rw [pow_add]
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp eq.ge
  have hi : 3^m < 2^d + 2^(u+1) := by
    unfold d
    rw [pow_add,← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (by omega)
  have lt : 2^d < 3^m := by
    have odd : 3^m % 2 = 1 := by rw [Nat.pow_mod, show 3%2 = 1 by decide, Nat.one_pow]
    have even : 2^d % 2 = 0 := by
      rw [show d = K+u+1 by dsimp [d]; omega,pow_succ,Nat.mul_mod_left]
    omega
  have md : m < d := by
    by_contra! le
    have h : 2*2^m ≤ 3^m := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [pow_add,pow_add]
      have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) j
      norm_num
      omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) le
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show u+1 ≤ d by dsimp [d]; omega)
    omega
  have close : K*3^m < (K+1)*2^d := by
    have b : K*2^(u+1) < 2^d := by
      unfold d
      rw [pow_add _ K]
      exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
    have := Nat.mul_le_mul_left K hi.le
    rw [Nat.mul_add] at this
    rw [Nat.succ_mul]
    omega
  let e := D * (d-m)
  have den : 2^(m*(2*D))*2^e*2^e = (2^d)^(2*D) := by
    rw [← pow_add, ← pow_add, ← pow_mul]
    congr 1
    dsimp [e]
    calc
      _ = (m+(d-m))*(2*D) := by ring
      _ = _ := by rw [Nat.add_sub_of_le md.le]
  have high : 3^m < 2^(d+1) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show u+1 ≤ d by dsimp [d]; omega)
    rw [pow_succ]
    omega
  have times := window m d mlo mhi lo high
  have time : m*(2*D)+e = (m+d)*D := by
    dsimp [e]
    calc
      _ = (m+(m+(d-m)))*D := by ring
      _ = _ := by rw [Nat.add_sub_of_le md.le]
  rw [← time] at times
  refine ⟨m*(2*D),e,times.1,times.2,Nat.mul_pos hD (by omega),dvd_mul_right _ _,
    dvd_mul_of_dvd_right (dvd_mul_left _ _) _, ?_⟩
  rw [den,pow_mul (3 : ℕ) m]
  exact ⟨Nat.pow_lt_pow_left lt (by omega), hK _ _ (Nat.two_pow_pos _) lo close⟩

/-- For odd k, the equation k*n + 1 = 2^(e+a+w) admits arbitrarily
large w. -/
private lemma large_width {k : ℕ} (hk : Odd k) (e a N : ℕ) :
    ∃ w n : ℕ, N ≤ w ∧ k*n+1 = 2^e*2^a*2^w := by
  let M := e+a+N
  have large : M ≤ k.totient*M :=
    Nat.le_mul_of_pos_left M (Nat.totient_pos.mpr (by obtain ⟨r,eq⟩ := hk; omega))
  have hit := (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hk)).pow M
  rw [one_pow,← pow_mul] at hit
  obtain ⟨n,eq⟩ := (Nat.modEq_iff_dvd' (Nat.two_pow_pos _)).mp hit.symm
  refine ⟨k.totient*M-(e+a),n,by have hm : M = e+a+N := rfl; omega,?_⟩
  rw [← pow_add,← pow_add,Nat.add_sub_of_le (by have hm : M = e+a+N := rfl; omega)]
  have := Nat.two_pow_pos (k.totient*M)
  omega

/-- Width estimate. Write v = 2^e = m+1, H+1 = 2^a, J = 2^w.
The odd modulus is k = u*v*m+h, where h is the approximation error. -/
private lemma window {u m H J h k n : ℕ}
    (hm : 0 < m) (hJ : 0 < J) (hh : 0 < h)
    (hk : k = u*(m+1)*m+h)
    (close : 4*(H+1)*h < u*(m+1)*(m+1))
    (eq : k*n+1 = (m+1)*(H+1)*J) :
    H*J < u*(m*n) ∧ u*(m*n) ≤ (H+1)*J := by
  have kp : 0 < k := by omega
  have small : 2*(H+1)*h < k := by
    have b := Nat.mul_le_mul_left (u*(m+1)) (show m+1 ≤ 2*m by omega)
    nlinarith
  have c : 2*(u*m) ≤ k := by
    have b := Nat.mul_le_mul_left (u*m) (show 2 ≤ m+1 by omega)
    nlinarith
  have identity : k*(u*(m*n)) + h*(H+1)*J + u*m = k*((H+1)*J) := by
    calc
      _ = u*m*(k*n+1) + h*(H+1)*J := by ring
      _ = _ := by rw [eq,hk]; ring
  have err : h*(H+1)*J + u*m < k*J := by
    have b := Nat.mul_lt_mul_of_pos_right small hJ
    have := Nat.le_mul_of_pos_right k hJ
    nlinarith
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := k)
    nlinarith
  · exact Nat.le_of_mul_le_mul_left (by omega) kp

/-- The divisibility identity accounts for all the low bits of the
endpoint, including the additive constant of the odd rule. -/
private lemma exact_end {u m H J k n z c : ℕ}
    (hz : z = k+u*(m+1)) (eq : k*n+1 = (m+1)*(H+1)*J)
    (seed : u*(m*n) = H*J+c+1) :
    z*(m*n)-1 = (m+1)*((H*(m+1)+m)*J+c) := by
  have identity : z*(m*n) + m = (m+1)*((H*(m+1)+m)*J+c) + 1 + m := by
    calc
      _ = m*(k*n+1) + (m+1)*(u*(m*n)) := by rw [hz]; ring
      _ = _ := by rw [eq,seed]; ring
  omega

private lemma ones (a : ℕ) : bits (2^a-1) = List.replicate a true := by
  induction a with
  | zero => decide +kernel
  | succ a ih =>
    cases a with
    | zero => decide +kernel
    | succ a =>
      have m : 0 < 2^(a+1)-1 :=
        Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero _))
      have eq : 2^(a+1+1)-1 = (2^(a+1)-1)*2^1+1 := by
        rw [Nat.pow_succ 2 (a+1),Nat.pow_one]
        omega
      rw [eq,bits_plus m (by decide),ih,List.replicate_succ (n:=a+1)]
      rfl

private lemma above {x B t : ℕ} (hx : 2^t*B < x) (i : ℕ) (hi : i ≤ t) :
    B < CollatzDescent.iterate x i := by
  by_contra! le
  have b := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hi) le
  have l := scaled_input_le_iterate x i
  have := Nat.le_mul_of_pos_left x (Nat.pow_pos (by decide : 0 < 3) (n := oddCount x i))
  omega

/-- Use any suitable near-power pair, including one obtained with an
explicit depth bound. The seed may be chosen after the cutoff is known. -/
theorem witness_of_runs {a s e : ℕ} (ha : 0 < a) (he : 0 < e)
    (lt : 2^s*2^e*2^e < 3^s)
    (close : (4*2^a)*3^s < (4*2^a+1)*(2^s*2^e*2^e)) :
    ∀ B : ℕ, ∃ (x : ℕ) (p : List Bool),
      (∀ i ≤ s+e, B < CollatzDescent.iterate x i) ∧ bits x = p ++ List.replicate a true ∧
      bits (CollatzDescent.iterate x (s+e)) = p ++ List.replicate (a+e) true := by
  intro B
  let H := 2^a-1
  let m := 2^e-1
  have hH : 0 < H := Nat.sub_pos_of_lt (Nat.one_lt_two_pow ha.ne')
  have hm : 0 < m := Nat.sub_pos_of_lt (Nat.one_lt_two_pow he.ne')
  have A : 2^a = H+1 := (Nat.sub_add_cancel (Nat.two_pow_pos a)).symm
  have E : 2^e = m+1 := (Nat.sub_add_cancel (Nat.two_pow_pos e)).symm
  obtain ⟨h,eqh⟩ := Nat.exists_eq_add_of_le lt.le
  have hh : 0 < h := by omega
  have err : 4*(H+1)*h < 2^s*(m+1)*(m+1) := by
    rw [← A,← E]
    rw [eqh,Nat.mul_add,Nat.succ_mul (4*2^a)] at close
    omega
  let k := 2^s*(m+1)*m+h
  have z : 3^s = k+2^s*(m+1) := by
    rw [eqh,E]
    dsimp [k]
    ring
  have odd : Odd k := by
    have odd₃ : 3^s % 2 = 1 := by rw [Nat.pow_mod,show 3%2 = 1 by decide,Nat.one_pow]
    have even : 2^s*(m+1) % 2 = 0 := by
      rw [← E,← pow_add,show s+e = (s+e-1)+1 by omega,pow_succ,Nat.mul_mod_left]
    exact ⟨k/2,by omega⟩
  obtain ⟨w,n,hw,eq⟩ := large_width odd e a (2^(s+e)*B)
  rw [A,E] at eq
  obtain ⟨lo,hi⟩ := window hm (Nat.two_pow_pos w) hh (show k = _ from rfl) err eq
  obtain ⟨c,seed⟩ := Nat.exists_eq_add_of_le lo
  rw [Nat.succ_add] at seed
  have small : c < 2^w := by rw [Nat.succ_mul] at hi; omega
  have pos : 0 < m*n := by
    by_contra! le
    rw [show m*n = 0 by omega,Nat.mul_zero] at lo
    omega
  have factor := exact_end z eq seed
  rw [← E] at factor
  have orbit := iterate_odd_then_even_of_factor _ _ _ _ pos factor
  rw [seed,Nat.succ_eq_add_one,Nat.add_sub_cancel] at orbit
  have large : 2^(s+e)*B < H*2^w+c := by
    have := Nat.le_mul_of_pos_left (2^w) hH
    have : w < 2^w := Nat.lt_two_pow_self
    omega
  refine ⟨H*2^w+c,low_columns c w,above large,?_,?_⟩
  · rw [bits_plus hH small,show bits H = _ from ones a]
  · have top : H*2^e+m = 2^(a+e)-1 := by
      rw [pow_add,A,E,Nat.succ_mul]
      omega
    rw [orbit,top,bits_plus (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))) small,ones]

/-- The same low-first word followed by a prescribed number a of ones
and then, at a later tick, by a+e ones for some positive multiple e of D.
The times t are multiples of D occurring with bounded gaps. For each
such t the entire segment can be made to exceed any prescribed B. -/
theorem frequent_witness (a D : ℕ) (ha : 0 < a) (hD : 0 < D) :
    ∃ W : ℕ, ∀ N : ℕ, ∃ t e : ℕ, N < t ∧ t ≤ N+W ∧
      0 < e ∧ D ∣ e ∧ D ∣ t ∧ e ≤ t ∧ t < 5*e ∧ ∀ B : ℕ, ∃ (x : ℕ) (p : List Bool),
      (∀ i ≤ t, B < CollatzDescent.iterate x i) ∧ bits x = p ++ List.replicate a true ∧
      bits (CollatzDescent.iterate x t) = p ++ List.replicate (a+e) true := by
  obtain ⟨W,frequent⟩ := runs D (4*2^a) hD (by positivity)
  refine ⟨W, ?_⟩
  intro N
  obtain ⟨s,e,loTime,hiTime,he,dvd,ds,lt,close⟩ := frequent N
  -- Four odd ticks per even tick would overshoot the target ratio.
  have slope : s < 4*e := by
    by_contra! bad
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le bad
    have base : 5 * 64^e ≤ 4 * 81^e := by
      obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le he
      rw [hi,pow_add,pow_add]
      have := Nat.pow_le_pow_left (by decide : 64 ≤ 81) i
      norm_num
      omega
    have bound : 5*(2^(4*e+j)*2^e*2^e) ≤ 4*3^(4*e+j) := by
      calc
        _ = (5*64^e)*2^j := by
          rw [show (64:ℕ) = 2^4*2*2 by decide, mul_pow, mul_pow, pow_add, pow_mul]
          ring
        _ ≤ (4*81^e)*3^j := Nat.mul_le_mul base (Nat.pow_le_pow_left (by decide) j)
        _ = _ := by rw [pow_add, pow_mul, Nat.mul_assoc]; rfl
    have := Nat.two_pow_pos a
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (show 4 ≤ 4*2^a by omega)
    have extra := Nat.mul_le_mul_left c lt.le
    rw [hc, Nat.add_mul (4+c) 1, Nat.one_mul, Nat.add_mul 4 c, Nat.add_mul 4 c] at close
    omega
  refine ⟨s+e,e,loTime,hiTime,he,dvd,dvd_add ds dvd,by omega,by omega,?_⟩
  exact witness_of_runs ha he lt close

/-- Fix one time and one extension length before varying the cutoff. -/
theorem uniform_witness (a D : ℕ) (ha : 0 < a) (hD : 0 < D) :
    ∃ t e : ℕ, 0 < e ∧ D ∣ e ∧ D ∣ t ∧ e ≤ t ∧ ∀ B : ℕ, ∃ (x : ℕ) (p : List Bool),
      (∀ i ≤ t, B < CollatzDescent.iterate x i) ∧ bits x = p ++ List.replicate a true ∧
      bits (CollatzDescent.iterate x t) = p ++ List.replicate (a+e) true := by
  obtain ⟨_,frequent⟩ := frequent_witness a D ha hD
  obtain ⟨t,e,_,_,he,de,dt,le,_,rest⟩ := frequent 0
  exact ⟨t,e,he,de,dt,le,rest⟩

/-- A single instance with a given cutoff. -/
theorem witness (a D B : ℕ) (ha : 0 < a) (hD : 0 < D) :
    ∃ (x t e : ℕ) (p : List Bool), 0 < t ∧ 0 < e ∧ D ∣ e ∧
      (∀ i ≤ t, B < CollatzDescent.iterate x i) ∧ bits x = p ++ List.replicate a true ∧
      bits (CollatzDescent.iterate x t) = p ++ List.replicate (a+e) true := by
  obtain ⟨t,e,he,dvd,_,le,all⟩ := uniform_witness a D ha hD
  obtain ⟨x,p,above,bx,by'⟩ := all B
  exact ⟨x,t,e,p,he.trans_le le,he,dvd,above,bx,by'⟩

end SmallMachineRank.SyncCover
