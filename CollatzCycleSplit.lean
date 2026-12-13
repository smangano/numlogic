import CollatzCycleWords

/-! Equal-length parity words with the same odd count have a cycle test with
two independent factors. A 24-step example sets the truth values of these
two factors independently using actual shortcut parity words. -/

namespace CollatzCycleSplit

open CollatzCycleWords

/-- Algebraic split when the first half offset is at least the second. -/
theorem split_of_le (p q a b : Nat) (qp : q ≤ p) (ba : b ≤ a)
    (cp : (p-q).Coprime (p+q)) (cm : (p-q).Coprime q) (cs : (p+q).Coprime q) :
    (p-q)*(p+q) ∣ q*a+p*b ↔ (p-q) ∣ a+b ∧ (p+q) ∣ a-b := by
  have minusEq : q*a+p*b = (p-q)*b+q*(a+b) := by
    rw [Nat.sub_mul, Nat.mul_add]
    have le := Nat.mul_le_mul_right b qp
    omega
  have plusEq : q*a+p*b = (p+q)*b+q*(a-b) := by
    rw [Nat.add_mul, Nat.mul_sub]
    have le := Nat.mul_le_mul_left q ba
    omega
  have factor (k c : Nat) (cop : k.Coprime q) (eq : q*a+p*b = k*b+q*c) :
      k ∣ q*a+p*b ↔ k ∣ c := by
    rw [eq, Nat.dvd_add_right (Nat.dvd_mul_right k b)]
    exact ⟨cop.dvd_of_dvd_mul_left, fun d => Nat.dvd_mul_left_of_dvd d q⟩
  rw [← factor (p-q) (a+b) cm minusEq, ← factor (p+q) (a-b) cs plusEq]
  exact ⟨fun h => ⟨Nat.dvd_trans (Nat.dvd_mul_right _ _) h,
    Nat.dvd_trans (Nat.dvd_mul_left _ _) h⟩,
    fun h => cp.mul_dvd_of_dvd_of_dvd h.1 h.2⟩

/-- Both factors act directly on the full concatenated numerator.
These separate equivalences identify which switch controls each factor. -/
theorem factor_tests (p q a b : Nat) (qp : q ≤ p)
    (cm : (p-q).Coprime q) (cs : (p+q).Coprime q) :
    ((p-q) ∣ q*a+p*b ↔ (p-q) ∣ a+b) ∧
    ((p+q) ∣ q*a+p*b ↔ a%(p+q) = b%(p+q)) := by
  have minusEq : q*a+p*b = (p-q)*b+q*(a+b) := by
    rw [Nat.sub_mul, Nat.mul_add]
    have le := Nat.mul_le_mul_right b qp
    omega
  have minus : (p-q) ∣ q*a+p*b ↔ (p-q) ∣ a+b := by
    rw [minusEq, Nat.dvd_add_right (Nat.dvd_mul_right _ _)]
    exact ⟨cm.dvd_of_dvd_mul_left, fun d => Nat.dvd_mul_left_of_dvd d q⟩
  have plusFor (x y : Nat) (yx : y ≤ x) :
      (p+q) ∣ q*x+p*y ↔ x%(p+q) = y%(p+q) := by
    have eq : q*x+p*y = (p+q)*y+q*(x-y) := by
      rw [Nat.add_mul, Nat.mul_sub]
      have le := Nat.mul_le_mul_left q yx
      omega
    rw [eq, Nat.dvd_add_right (Nat.dvd_mul_right _ _)]
    constructor
    · intro h
      obtain ⟨t, ht⟩ := cs.dvd_of_dvd_mul_left h
      have e : x = y+t*(p+q) := by rw [Nat.mul_comm] at ht; omega
      rw [e]; simp
    · intro h
      have xeq := Nat.mod_add_div x (p+q)
      have yeq := Nat.mod_add_div y (p+q)
      have diff : x-y = (p+q)*(x/(p+q)-y/(p+q)) := by
        rw [Nat.mul_sub]; omega
      exact Nat.dvd_mul_left_of_dvd ⟨_, diff⟩ q
  have plus : (p+q) ∣ q*a+p*b ↔ a%(p+q) = b%(p+q) := by
    by_cases h : b ≤ a
    · exact plusFor a b h
    · have ab : a ≤ b := by omega
      have complement : (q*a+p*b)+(q*b+p*a)=(p+q)*(a+b) := by
        simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
      have total : (p+q) ∣ (q*a+p*b)+(q*b+p*a) := ⟨_, complement⟩
      have equiv : (p+q) ∣ q*a+p*b ↔ (p+q) ∣ q*b+p*a :=
        ⟨fun d => (Nat.dvd_add_right d).mp total,
         fun d => (Nat.dvd_add_iff_left d).mpr total⟩
      rw [equiv, plusFor b a ab]; exact eq_comm
  exact ⟨minus,plus⟩

/-- The order-free test uses congruence of the two offsets modulo p+q. -/
theorem split (p q a b : Nat) (qp : q ≤ p)
    (cp : (p-q).Coprime (p+q)) (cm : (p-q).Coprime q) (cs : (p+q).Coprime q) :
    (p-q)*(p+q) ∣ q*a+p*b ↔ (p-q) ∣ a+b ∧ a%(p+q) = b%(p+q) := by
  obtain ⟨minus,plus⟩ := factor_tests p q a b qp cm cs
  rw [← minus, ← plus]
  exact ⟨fun h => ⟨Nat.dvd_trans (Nat.dvd_mul_right _ _) h,
    Nat.dvd_trans (Nat.dvd_mul_left _ _) h⟩,
    fun h => cp.mul_dvd_of_dvd_of_dvd h.1 h.2⟩

/-- The three coprimality conditions in the split hold automatically for
a nonempty half word with contracting linear coefficient. -/
theorem powers_coprime (k s : Nat) (hk : 0 < k) (hle : 3^s ≤ 2^k) :
    let p := 2^k
    let q := 3^s
    (p-q).Coprime (p+q) ∧ (p-q).Coprime q ∧ (p+q).Coprime q := by
  let p := 2^k
  let q := 3^s
  change (p-q).Coprime (p+q) ∧ (p-q).Coprime q ∧ (p+q).Coprime q
  have le : q ≤ p := hle
  have co : p.Coprime q := (show Nat.Coprime 2 3 by decide).pow k s
  have cm : (p-q).Coprime q := by
    simpa only [Nat.coprime_iff_gcd_eq_one, Nat.gcd_sub_self_left le] using co
  have cs : (p+q).Coprime q := by
    simpa only [Nat.coprime_iff_gcd_eq_one, Nat.gcd_add_self_left] using co
  have hq : q%2=1 := by dsimp [q]; rw [Nat.pow_mod]; simp
  have hp : p%2=0 := by
    obtain ⟨l, e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [p,e,Nat.pow_succ]
  have odd : (p-q)%2=1 := by omega
  have c2 : (p-q).Coprime 2 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec 2, odd]
    decide
  refine ⟨?_,cm,cs⟩
  have plus : p+q = 2*q+(p-q) := by omega
  rw [Nat.coprime_iff_gcd_eq_one, plus, Nat.gcd_add_self_right]
  exact (c2.mul_right cm).gcd_eq_one

/-- Individual tests on the full parity-word offset. -/
theorem word_factors (u v : List Bool)
    (weight : ones v = ones u) (nonempty : 0 < u.length)
    (contract : 3^(ones u) ≤ 2^u.length) :
    let p := 2^u.length
    let q := 3^(ones u)
    ((p-q) ∣ offset (u++v) ↔ (p-q) ∣ offset u + offset v) ∧
    ((p+q) ∣ offset (u++v) ↔ offset u % (p+q) = offset v % (p+q)) := by
  obtain ⟨_,cm,cs⟩ := powers_coprime u.length (ones u) nonempty contract
  rw [offset_append, weight]
  exact factor_tests _ _ _ _ contract cm cs

/-- A single word with matched half lengths and odd counts. Its *entire*
denominator divides exactly when the sum and difference conditions hold. -/
theorem word_split (u v : List Bool) (len : v.length = u.length)
    (weight : ones v = ones u) (nonempty : 0 < u.length)
    (contract : 3^(ones u) ≤ 2^u.length) :
    (2^(u++v).length-3^(ones (u++v))) ∣ offset (u++v) ↔
      ((2^u.length-3^(ones u)) ∣ offset u+offset v) ∧
      offset u % (2^u.length+3^(ones u)) = offset v % (2^u.length+3^(ones u)) := by
  rw [List.length_append, ones_append, offset_append, len, weight, Nat.pow_add, Nat.pow_add]
  let p := 2^u.length
  let q := 3^(ones u)
  have le : q ≤ p := contract
  have diff : (p-q)*(p+q) = p*p-q*q := by
    rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm q p]
    omega
  obtain ⟨cp,cm,cs⟩ := powers_coprime u.length (ones u) nonempty contract
  change p*p-q*q ∣ q*offset u+p*offset v ↔ _
  rw [← diff]
  exact split p q _ _ le cp cm cs

/-- Three actual ten-step words with one affine offset in arithmetic
progression. Bits are written in time order, with true for an odd step. -/
def low : List Bool := [true,true,true,true,true,false,false,false,false,false]
def middle : List Bool := [true,false,true,false,true,false,true,false,true,false]
def high : List Bool := [true,true,false,false,false,false,true,true,true,false]

theorem triad_offsets : offset low = 211 ∧ offset middle = 781 ∧ offset high = 1351 := by decide

def half (common asymmetric upper : Bool) : List Bool :=
  (if common then [false,true] else [true,false]) ++
    (if asymmetric then (if upper then high else low) else middle)

def exampleWord (common asymmetric : Bool) :=
  half common asymmetric true ++ half common asymmetric false

/-- Changing one switch leaves the other factor test untouched. -/
theorem two_controls : ∀ x y : Bool,
    (3367 ∣ offset (half x y true) + offset (half x y false) ↔ x = false) ∧
    (4825 ∣ offset (half x y true) - offset (half x y false) ↔ y = false) := by decide

/-- They gate the full cycle denominator for these 24-step words. -/
theorem full_test : ∀ x y : Bool,
    ((2^(exampleWord x y).length - 3^(ones (exampleWord x y))) ∣ offset (exampleWord x y)) ↔
      x = false ∧ y = false := by decide

theorem accepted_seed :
    offset (exampleWord false false) / (2^(exampleWord false false).length - 3^(ones (exampleWord false false))) = 1 := by decide

/-- Given the starting integer and the number of iterations, the actual
parity word is unique. -/
theorem follows_unique (u v : List Bool) (n : Nat) (len : u.length = v.length)
    (hu : Follows u n) (hv : Follows v n) : u = v := by
  induction u generalizing v n with
  | nil => simpa using len.symm
  | cons b u ih =>
    cases v with
    | nil => simp at len
    | cons c v =>
      obtain ⟨hb, hu⟩ := hu
      obtain ⟨hc, hv⟩ := hv
      have same : b = c := by cases b <;> cases c <;> simp_all
      subst c
      have := ih v (CollatzDescent.step n) (by simpa using len) hu hv
      simp [this]

/-- The finite positive cycle-divisibility test; positivity of the offset
excludes the all-zero word and its zero seed. -/
def PositiveTest (w : List Bool) : Prop :=
  3^(ones w) < 2^w.length ∧ (2^w.length-3^(ones w)) ∣ offset w ∧ 0 < offset w

private theorem positive_witness {w : List Bool} (hw : PositiveTest w) :
    ∃ n > 0, Follows w n ∧ CollatzDescent.iterate n w.length = n := by
  obtain ⟨contracts,dvd,nonzero⟩ := hw
  obtain ⟨n,word,loop⟩ := (cycle_dvd_iff w contracts).mp dvd
  refine ⟨n, ?_, word, loop⟩
  by_cases h : n=0
  · subst n
    have eq := (affine_iff w 0 0).mpr ⟨word,loop⟩
    simp at eq
    omega
  · omega

/-- Any three distinct positive integrality successes at a single length
force a genuine nontrivial ordinary Collatz cycle. In particular a faithful
fixed-length encoding cannot give three distinct accepting words on its
diagonal without simultaneously giving such a cycle. -/
theorem three_accepts_force_nontrivial (u v w : List Bool)
    (lv : u.length = v.length) (lw : u.length = w.length)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (tu : PositiveTest u) (tv : PositiveTest v) (tw : PositiveTest w) :
    ∃ z ∈ [u,v,w], ∃ n > 2, Follows z n ∧ CollatzDescent.iterate n z.length = n := by
  obtain ⟨a,ha,ua,la⟩ := positive_witness tu
  obtain ⟨b,hb,vb,lb⟩ := positive_witness tv
  obtain ⟨c,hc,wc,lc⟩ := positive_witness tw
  have ab : a ≠ b := fun h => uv (follows_unique _ _ _ lv ua (h.symm ▸ vb))
  have ac : a ≠ c := fun h => uw (follows_unique _ _ _ lw ua (h.symm ▸ wc))
  have bc : b ≠ c := fun h => vw (follows_unique _ _ _ (lv.symm.trans lw) vb (h.symm ▸ wc))
  by_cases bigA : 2 < a
  · exact ⟨u, by simp, a,bigA,ua,la⟩
  by_cases bigB : 2 < b
  · exact ⟨v, by simp, b,bigB,vb,lb⟩
  exact ⟨w, by simp, c,by omega,wc,lc⟩

end CollatzCycleSplit
