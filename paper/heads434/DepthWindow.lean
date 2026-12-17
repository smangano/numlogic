import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# A computable depth bound for the first common miss

Use A bins for the normalized powers of three up to exponent A. If the
ratio given by a repeated bin is below one, start at 3/2 and multiply
by that ratio until the next step would cross one. The integer gap
between the two powers bounds the number of steps. Finally raise to
the power 2D, spending at most one unit of precision per factor.
-/

namespace SmallMachineRank.Depth

private lemma tighten {a k x y : ℕ} (ha : a ≤ k) (h : k*x < (k+1)*y) :
    a*x < (a+1)*y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ha
  by_cases xy : y ≤ x
  · have := Nat.mul_le_mul_left d xy
    simp only [Nat.add_mul,Nat.one_mul] at h ⊢
    omega
  · have := Nat.mul_le_mul_left a (show x ≤ y by omega)
    rw [Nat.succ_mul]
    omega

/-- Finite version of the normalized-bin argument in CollatzPowerPrefixes. -/
private lemma near_powers (A : ℕ) (hA : 0 < A) :
    ∃ b d : ℕ, 0 < b ∧ b ≤ A ∧ 3^b ≠ 2^d ∧
      A*3^b < (A+1)*2^d ∧ A*2^d < (A+1)*3^b := by
  let l (i : ℕ) := (3^i : ℕ).log2
  let f (i : ℕ) := A*3^i / 2^l i
  have pos (i : ℕ) : 0 < 2^l i := Nat.two_pow_pos _
  have lo (i : ℕ) : A ≤ f i :=
    (Nat.le_div_iff_mul_le (pos i)).mpr
      (Nat.mul_le_mul_left A (Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide)))))
  have hi (i : ℕ) : f i < A*2 := by
    apply (Nat.div_lt_iff_lt_mul (pos i)).mpr
    have h : 3^i < 2^(l i+1) := Nat.lt_log2_self
    rw [Nat.pow_succ,Nat.mul_comm] at h
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left h hA
  have repeat_bin : ∃ i j, i < j ∧ j ≤ A ∧ f i = f j := by
    have card : (Finset.Ico A (A*2)).card < (Finset.range (A+1)).card := by
      rw [Nat.card_Ico,Finset.card_range]
      omega
    obtain ⟨i,hi',j,hj',ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (f := f) card (fun n _ => Finset.mem_Ico.mpr ⟨lo n,hi n⟩)
    rw [Finset.mem_range] at hi' hj'
    rcases Nat.lt_or_gt_of_ne ne with less | more
    · exact ⟨i,j,less,by omega,eq⟩
    · exact ⟨j,i,more,by omega,eq.symm⟩
  obtain ⟨i,j,ij,hj,eq⟩ := repeat_bin
  have lij : l i ≤ l j := by
    have h : 2^l i < 2^(l j+1) :=
      Nat.lt_of_le_of_lt (Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide) : 0 < 3^i)))
        (Nat.lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 3) ij) Nat.lt_log2_self)
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h)
  obtain ⟨b,ib⟩ := Nat.exists_eq_add_of_le ij.le
  obtain ⟨d,id⟩ := Nat.exists_eq_add_of_le lij
  have scale : 2^l j = 2^l i * 2^d := by rw [id,Nat.pow_add]
  have scale3 : A*3^j = A*3^i * 3^b := by rw [ib,Nat.pow_add,Nat.mul_assoc]
  have bin (n : ℕ) : f n * 2^l n ≤ A*3^n ∧ A*3^n < (f n+1)*2^l n :=
    ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul (pos n)).mp (Nat.lt_succ_self (f n))⟩
  obtain ⟨li,ui⟩ := bin i
  obtain ⟨lj,uj⟩ := bin j
  rw [← eq,scale,scale3,← Nat.mul_assoc] at lj uj
  refine ⟨b,d,by omega,by omega,?_,tighten (lo i) ?_,tighten (lo i) ?_⟩
  · intro he
    have h3 : 3^b % 2 = 1 := by rw [Nat.pow_mod,show 3%2 = 1 by decide,Nat.one_pow]
    cases d with
    | zero =>
      have := Nat.pow_lt_pow_right (by decide : 1 < 3) (show 0 < b by omega)
      simp at he
      omega
    | succ d =>
      rw [he,Nat.pow_succ,Nat.mul_mod_left] at h3
      omega
  · apply Nat.lt_of_mul_lt_mul_right (a := 2^l i)
    calc
      _ = f i * 2^l i * 3^b := by ac_rfl
      _ < (f i+1) * 2^l i * 2^d := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ li) uj
      _ = _ := by ac_rfl
  · apply Nat.lt_of_mul_lt_mul_right (a := 2^l i)
    calc
      _ = f i * 2^l i * 2^d := by ac_rfl
      _ < (f i+1) * 2^l i * 3^b :=
        Nat.lt_of_le_of_lt lj (Nat.mul_lt_mul_of_pos_right ui (Nat.pow_pos (by decide)))
      _ = _ := by ac_rfl

/-- The last step at which (3/2)(x/y)^k is strictly above one.
Bernoulli's inequality gives (y/x)^K ≥ 2 if K(y-x) ≥ x. -/
private lemma last_step {A x y K : ℕ} (hx : 0 < x) (lt : x < y)
    (close : A*y < (A+1)*x) (gap : x ≤ K*(y-x)) :
    ∃ k < K, 2*y^k < 3*x^k ∧ A*(3*x^k) < (A+1)*(2*y^k) := by
  let z := y-x
  have eq : x+z = y := Nat.add_sub_of_le lt.le
  have bernoulli (k : ℕ) : (x+k*z)*x^k ≤ x*y^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step : (x+(k+1)*z)*x ≤ (x+k*z)*y := by
        rw [Nat.succ_mul,← Nat.add_assoc,Nat.add_mul,← eq,Nat.mul_add]
        rw [Nat.mul_comm z x]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right z (Nat.le_add_right _ _)) _
      calc
        _ = (x+(k+1)*z)*x*x^k := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (x+k*z)*y*x^k := Nat.mul_le_mul_right _ step
        _ = (x+k*z)*x^k*y := by ac_rfl
        _ ≤ x*y^k*y := Nat.mul_le_mul_right y ih
        _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]
  have twice : 2*x^K ≤ y^K := by
    apply Nat.le_of_mul_le_mul_left _ hx
    rw [← Nat.mul_assoc,Nat.mul_two]
    exact (Nat.mul_le_mul_right _ (Nat.add_le_add_left gap x)).trans (bernoulli K)
  have done : 3*x^K ≤ 2*y^K := by omega
  have hit : ∃ j : ℕ, 3*x^j ≤ 2*y^j := ⟨K,done⟩
  have top := Nat.find_spec hit
  have bound : Nat.find hit ≤ K := Nat.find_min' hit done
  cases hk : Nat.find hit with
  | zero => simp [hk] at top
  | succ k =>
    have bot : 2*y^k < 3*x^k :=
      Nat.lt_of_not_ge (Nat.find_min hit (show k < Nat.find hit by omega))
    rw [hk,pow_succ,pow_succ,← Nat.mul_assoc,← Nat.mul_assoc] at top
    refine ⟨k,by omega,bot,?_⟩
    apply Nat.lt_of_mul_lt_mul_right (a := x)
    calc
      _ = A*(3*x^k*x) := Nat.mul_assoc _ _ _
      _ ≤ A*(2*y^k*y) := Nat.mul_le_mul_left A top
      _ = 2*y^k*(A*y) := by ac_rfl
      _ < 2*y^k*((A+1)*x) :=
        Nat.mul_lt_mul_of_pos_left close (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
      _ = _ := by ac_rfl

private lemma above_one (A K : ℕ) (hA : 0 < A)
    (hK : ∀ b d : ℕ, 0 < b → b ≤ A → 3^b < 2^d → 3^b ≤ K*(2^d-3^b)) :
    ∃ m n : ℕ, 0 < m ∧ m ≤ A*K ∧ 2^n < 3^m ∧ A*3^m < (A+1)*2^n := by
  obtain ⟨b,d,hb,le,ne,hi,lo⟩ := near_powers A hA
  rcases Nat.lt_or_gt_of_ne ne with lower | higher
  · obtain ⟨k,hk,bot,top⟩ := last_step (Nat.pow_pos (by decide)) lower lo (hK b d hb le lower)
    refine ⟨1+b*k,1+d*k,by omega,?_,?_⟩
    · have bound := Nat.mul_le_mul le (show k+1 ≤ K from hk)
      rw [Nat.mul_succ] at bound
      omega
    · rw [pow_add,pow_add,pow_mul,pow_mul,pow_one,pow_one]
      exact ⟨bot,top⟩
  · have pos : 0 < K := by
      have h := hK 1 2 (by decide) hA (by decide)
      rw [show (2:ℕ)^2-3^1 = 1 by decide,Nat.mul_one] at h
      omega
    exact ⟨b,d,hb,le.trans (Nat.le_mul_of_pos_right _ pos),higher,hi⟩

/-- Multiplying by x/y costs only one unit in the coefficient bound.
The factors (B+i+1)/(B+i) telescope. -/
private lemma power_error {x y A : ℕ} (hy : 0 < y) (fine : A*x < (A+1)*y)
    (n B : ℕ) (hn : 0 < n) (le : B+n ≤ A) :
    B*x^n < (B+n)*y^n := by
  induction n generalizing B with
  | zero => omega
  | succ n ih =>
    have one := tighten (show B ≤ A by omega) fine
    by_cases nz : n = 0
    · simpa [nz] using one
    have prev := ih (B+1) (by omega) (by omega)
    calc
      _ = (B*x)*x^n := by rw [pow_succ]; ac_rfl
      _ ≤ ((B+1)*y)*x^n := Nat.mul_le_mul_right _ one.le
      _ = (B+1)*x^n*y := by ac_rfl
      _ < (B+1+n)*y^n*y := Nat.mul_lt_mul_of_pos_right prev hy
      _ = _ := by rw [show B+1+n = B+(n+1) by omega,pow_succ,Nat.mul_assoc]

/-- Number of bins needed to control the error after raising to 2D. -/
def bins (a D : ℕ) : ℕ := 2*D*(4*2^a+1)

/-- Depth bound with K bounding the reciprocal relative gap from above. -/
def limitParam (a D K : ℕ) : ℕ := 3*D*(bins a D*K)

/-- The elementary specialization uses that distinct powers differ by at least one. -/
def limit (a D : ℕ) : ℕ := limitParam a D (3^bins a D)

/-- Only the gaps on the side 3^b < 2^d need a quantitative estimate. -/
theorem runs_param (a D K : ℕ) (ha : 0 < a) (hD : 0 < D)
    (hK : ∀ b d : ℕ, 0 < b → b ≤ bins a D → 3^b < 2^d → 3^b ≤ K*(2^d-3^b)) :
    ∃ s e : ℕ, 0 < e ∧ D ∣ e ∧ D ∣ s ∧ s+e ≤ limitParam a D K ∧
      2^s*2^e*2^e < 3^s ∧ (4*2^a)*3^s < (4*2^a+1)*(2^s*2^e*2^e) := by
  let C := 4*2^a
  let A := bins a D
  have hA : 2 ≤ A := by
    calc
      _ ≤ 2^a := Nat.one_lt_two_pow ha.ne'
      _ ≤ C+1 := by dsimp [C]; omega
      _ ≤ A := Nat.le_mul_of_pos_left _ (by omega : 0 < 2*D)
  obtain ⟨m,n,hm,cap,lt,close⟩ := above_one A K (by omega) hK
  have lower : m < n := by
    by_contra! le
    have over : 3*2^m ≤ 2*3^m := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [pow_add,pow_add,pow_one,pow_one]
      have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) j
      omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) le
    have := tighten hA close
    omega
  have upper : n ≤ 2*m := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact lt.le.trans (Nat.pow_le_pow_left (by decide) _)
  let e := D*(n-m)
  have den : 2^(m*(2*D))*2^e*2^e = (2^n)^(2*D) := by
    rw [← pow_add,← pow_add,← pow_mul]
    congr 1
    dsimp [e]
    calc
      _ = (m+(n-m))*(2*D) := by ring
      _ = _ := by rw [Nat.add_sub_of_le lower.le]
  refine ⟨m*(2*D),e,Nat.mul_pos hD (by omega),dvd_mul_right _ _,
    dvd_mul_of_dvd_right (dvd_mul_left _ _) _,?_,?_⟩
  · calc
      _ ≤ m*(2*D)+D*m := Nat.add_le_add_left (Nat.mul_le_mul_left D (by omega)) _
      _ = 3*D*m := by ring
      _ ≤ limitParam a D K := Nat.mul_le_mul_left _ cap
  · rw [den,pow_mul (3 : ℕ) m]
    refine ⟨Nat.pow_lt_pow_left lt (by omega),?_⟩
    have h : 2*D*C+2*D = A := (Nat.mul_succ (2*D) C).symm
    have bound := power_error (Nat.two_pow_pos _) close (2*D) (2*D*C) (by omega) h.le
    rw [h,Nat.mul_assoc] at bound
    apply Nat.lt_of_mul_lt_mul_left (a := 2*D)
    exact bound.trans_eq (Nat.mul_assoc (2*D) (C+1) _)

/-- Both run lengths can be chosen divisible by D within the elementary bound. -/
theorem runs_dvd (a D : ℕ) (ha : 0 < a) (hD : 0 < D) :
    ∃ s e : ℕ, 0 < e ∧ D ∣ e ∧ D ∣ s ∧ s+e ≤ limit a D ∧
      2^s*2^e*2^e < 3^s ∧ (4*2^a)*3^s < (4*2^a+1)*(2^s*2^e*2^e) := by
  apply runs_param a D (3^bins a D) ha hD
  intro b d _ le lt
  exact (Nat.pow_le_pow_right (by decide : 0 < 3) le).trans
    (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt lt))

/-- The elementary depth bound has binary logarithm at most 27·D·2^a. -/
theorem limit_le_pow (a D : ℕ) (ha : 0 < a) : limit a D ≤ 2^(27*D*2^a) := by
  let B := D*(4*2^a+1)
  have eq : bins a D = 2*B := Nat.mul_assoc _ _ _
  have lower : 2 ≤ 2^a := Nat.one_lt_two_pow ha.ne'
  have left : 3*D ≤ B := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left D (by omega)
  have right : 2*B ≤ 2^B := by
    cases B with
    | zero => decide
    | succ b =>
      rw [pow_succ,Nat.mul_comm 2 (b+1)]
      exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  have upper : 6*B ≤ 27*D*2^a := by
    calc
      _ = D*(6*(4*2^a+1)) := by dsimp [B]; ring
      _ ≤ D*(27*2^a) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  unfold limit limitParam
  rw [eq]
  calc
    _ ≤ 2^B*(2^B*(2^2)^(2*B)) :=
      Nat.mul_le_mul (left.trans Nat.lt_two_pow_self.le)
        (Nat.mul_le_mul right (Nat.pow_le_pow_left (by decide) _))
    _ = 2^(6*B) := by rw [← pow_mul,← pow_add,← pow_add]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) upper

end SmallMachineRank.Depth
