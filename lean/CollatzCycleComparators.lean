import CollatzCycleSplit

/-! Two exact global comparisons on independently supplied words using the
two factors of the ordinary shortcut cycle denominator. -/

namespace CollatzCycleComparators

open CollatzCycleWords

inductive Digit where
  | low | center | high
  deriving DecidableEq

def flip : Digit → Digit
  | .low => .high
  | .center => .center
  | .high => .low

def block : Digit → List Bool
  | .low => CollatzCycleSplit.low
  | .center => CollatzCycleSplit.middle
  | .high => CollatzCycleSplit.high

def word (u : List Digit) : List Bool := u.flatMap block

private theorem counts (d : Digit) :
    (block d).length = 10 ∧ ones (block d) = 5 := by cases d <;> decide

theorem sizes (u : List Digit) :
    (word u).length = 10*u.length ∧ ones (word u) = 5*u.length := by
  induction u with
  | nil => decide
  | cons a u ih =>
    simp only [word, List.flatMap_cons, List.length_append, ones_append] at *
    rw [(counts a).1, (counts a).2, ih.1, ih.2, List.length_cons] <;> omega

def gap (m : Nat) := 1024^m - 243^m

private theorem gap_add (m : Nat) : gap m + 243^m = 1024^m :=
  Nat.sub_add_cancel (Nat.pow_le_pow_left (by decide) m)

private theorem gap_step (m : Nat) : gap (m+1) = 781*243^m + 1024*gap m := by
  have h := gap_add m
  have t := gap_add (m+1)
  rw [Nat.pow_succ', Nat.pow_succ'] at t
  omega

def val (u : List Digit) := offset (word u)

private theorem val_cons (d : Digit) (u : List Digit) :
    val (d::u) = 243^u.length * offset (block d) + 1024*val u := by
  change offset (block d ++ word u) = _
  rw [offset_append, (sizes u).2, (counts d).1, Nat.pow_mul]; rfl

private theorem paired (d : Digit) :
    offset (block d) + offset (block (flip d)) = 1562 := by cases d <;> decide

theorem complementary (u : List Digit) :
    val u + val (u.map flip) = 2*gap u.length := by
  induction u with
  | nil => decide
  | cons a u ih =>
    simp only [List.map_cons, val_cons, List.length_map, List.length_cons, gap_step]
    rw [show ∀ x y z w : Nat, x+y+(z+w) = (x+z)+(y+w) by intros; omega,
      ← Nat.mul_add, paired, ← Nat.mul_add, ih]
    omega

private theorem digits_odd (d : Digit) : offset (block d) % 2 = 1 := by cases d <;> decide

private theorem odd_value (w : List Digit) (h : 0 < w.length) : val w % 2 = 1 := by
  cases w with
  | nil => simp at h
  | cons d u =>
    rw [val_cons, Nat.add_mod, Nat.mul_mod, Nat.pow_mod 243 _ 2, digits_odd]
    simp [Nat.mul_mod 1024]

private theorem odd_power (m : Nat) : 243^m % 2 = 1 := by rw [Nat.pow_mod]; simp

private theorem even_power (m : Nat) (pos : 0<m) : 1024^m % 2 = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.pow_succ']; omega

private theorem value_bound (w : List Digit) (h : 0<w.length) : val w < 2*gap w.length := by
  have := complementary w
  have hp : 0 < (w.map flip).length := by simpa
  have := odd_value _ hp
  omega

/-- The low three bits of the offset determine the first block once the
length is fixed. Removing the first block gives the same question again. -/
theorem val_inj (u v : List Digit) (len : u.length=v.length) (eq : val u=val v) : u=v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp at len
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      rw [val_cons, val_cons, ← len] at eq
      have residue := congrArg (· % 8) eq
      simp only [Nat.add_mod, Nat.mul_mod 1024, show 1024 % 8 = 0 by decide, Nat.zero_mul,
        Nat.add_zero, Nat.mod_mod] at residue
      have rc : 243^u.length % 8 = 1 ∨ 243^u.length % 8 = 3 := by
        generalize u.length = n
        induction n with
        | zero => decide
        | succ n ih =>
          rw [Nat.pow_succ, Nat.mul_mod]
          rcases ih with H|H <;> rw [H] <;> decide
      have ab : a=b := by
        rw [Nat.mul_mod, Nat.mul_mod (243^u.length) (offset (block b))] at residue
        rcases rc with H|H <;> rw [H] at residue <;>
          cases a <;> cases b <;> first | rfl | contradiction
      subst b
      apply congrArg (List.cons a)
      apply ih _ len
      omega

private theorem small_same (d a b : Nat) (odd : d%2=1)
    (ha : a<2*d) (hb : b<2*d) (pa : a%2=1) (pb : b%2=1) :
    a%d=b%d ↔ a=b := by
  constructor
  · intro h
    have rem (x : Nat) (lt : x<2*d) : x%d=x ∨ x%d+d=x := by
      by_cases s : x<d
      · exact Or.inl (Nat.mod_eq_of_lt s)
      · right
        rw [Nat.mod_eq_sub_mod (by omega : d ≤ x), Nat.mod_eq_of_lt (by omega : x-d<d)]
        omega
    rcases rem a ha with e|e <;> rcases rem b hb with f|f <;> omega
  · rintro rfl; rfl

private theorem exact_sum (d a b : Nat) (odd : d%2=1)
    (ha : a<2*d) (hb : b<2*d) (pa : a%2=1) (pb : b%2=1) :
    d ∣ a+b ↔ a+b=2*d := by
  constructor
  · rintro ⟨k, hk⟩
    have pos : 0<d := by omega
    have bound : k<4 := by
      apply Nat.lt_of_not_ge
      intro bad
      have := Nat.mul_le_mul_left d bad
      omega
    have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases cases with h|h|h|h <;> subst k <;> omega
  · intro h; exact ⟨2, by omega⟩

/-- For every pair of independently chosen digit sequences of the same positive
length, the minus factor tests exact symbolwise complement, and the plus factor
tests exact equality. Neither half needs access to the other when it is built. -/
theorem comparisons (u v : List Digit) (len : v.length=u.length) (pos : 0<u.length) :
    (gap u.length ∣ val u+val v ↔ u=v.map flip) ∧
    (val u % (1024^u.length+243^u.length) = val v % (1024^u.length+243^u.length) ↔ u=v) := by
  have hu := value_bound u pos
  have hv := value_bound v (by omega)
  have ou := odd_value u pos
  have ov := odd_value v (by omega)
  have ev := even_power u.length pos
  have od := odd_power u.length
  have diff := gap_add u.length
  rw [len] at hv
  constructor
  · rw [exact_sum _ _ _ (by omega) hu hv ou ov]
    have cv := complementary v
    rw [len] at cv
    constructor
    · intro e
      apply val_inj _ _ (by simp [len])
      omega
    · intro e
      have := congrArg val e
      omega
  · have grow : gap u.length ≤ 1024^u.length+243^u.length :=
      Nat.le_trans (Nat.sub_le ..) (Nat.le_add_right ..)
    have bound := Nat.mul_le_mul_left 2 grow
    rw [small_same _ _ _ (by omega) (Nat.lt_of_lt_of_le hu bound) (Nat.lt_of_lt_of_le hv bound) ou ov]
    exact ⟨val_inj _ _ len.symm, fun e => congrArg val e⟩

/-- Each test concerns a divisor of the actual numerator of the combined
word, with the input halves constructed separately. -/
theorem full_factors (u v : List Digit) (len : v.length=u.length) (pos : 0<u.length) :
    ((1024^u.length-243^u.length) ∣ offset (word u ++ word v) ↔ u=v.map flip) ∧
    ((1024^u.length+243^u.length) ∣ offset (word u ++ word v) ↔ u=v) := by
  have h := CollatzCycleSplit.word_factors (word u) (word v)
    (by rw [(sizes v).2, (sizes u).2, len]) (by rw [(sizes u).1]; omega) (by
      rw [(sizes u).1, (sizes u).2, Nat.pow_mul, Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide) _)
  simp only [(sizes u).1, (sizes u).2, Nat.pow_mul] at h
  exact ⟨h.1.trans (comparisons u v len pos).1, h.2.trans (comparisons u v len pos).2⟩

theorem whole_word (u v : List Digit) (len : v.length=u.length) (pos : 0<u.length) :
    (2^(word u ++ word v).length - 3^(ones (word u ++ word v))) ∣ offset (word u ++ word v) ↔
    u=v.map flip ∧ u=v := by
  have h := CollatzCycleSplit.word_split (word u) (word v)
    (by rw [(sizes v).1, (sizes u).1, len]) (by rw [(sizes v).2, (sizes u).2, len])
    (by rw [(sizes u).1]; omega) (by
      rw [(sizes u).1, (sizes u).2, Nat.pow_mul, Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide) _)
  rw [(sizes u).1, (sizes u).2, Nat.pow_mul, Nat.pow_mul] at h
  change _ ↔ (gap u.length ∣ val u+val v ∧ val u%_ = val v%_) at h
  rw [h, (comparisons u v len pos).1, (comparisons u v len pos).2]

private theorem fixed_digits (u : List Digit) :
    u = u.map flip ↔ ∀ a ∈ u, a = Digit.center := by
  induction u with
  | nil => simp
  | cons a u ih =>
    cases a <;> simp [flip, ih]

/-- Joint acceptance leaves just the alternating parity word starting at 1. -/
theorem accepted_words (u v : List Digit) (len : v.length=u.length) (pos : 0<u.length) :
    (2^(word u ++ word v).length - 3^(ones (word u ++ word v))) ∣ offset (word u ++ word v) ↔
    u=v ∧ ∀ a ∈ u, a=Digit.center := by
  rw [whole_word u v len pos]
  constructor
  · rintro ⟨comp, rfl⟩
    exact ⟨rfl, (fixed_digits u).mp comp⟩
  · rintro ⟨rfl, center⟩
    exact ⟨(fixed_digits u).mpr center, rfl⟩

private theorem map_twice (u : List Digit) : (u.map flip).map flip = u := by
  induction u with
  | nil => rfl
  | cons d u ih => cases d <;> simp [flip, ih]

/-- Independent payloads of arbitrary lengths: the minus factor reads only x
and the plus factor reads only y. In each payload the center digit is neutral. -/
theorem two_payloads (x y : List Digit) (nonempty : 0 < (x++y).length) :
    let u := x++y
    let v := x++y.map flip
    let a := offset (word u ++ word v)
    ((1024^u.length-243^u.length) ∣ a ↔ ∀ d ∈ x, d=Digit.center) ∧
    ((1024^u.length+243^u.length) ∣ a ↔ ∀ d ∈ y, d=Digit.center) := by
  dsimp only
  have h := full_factors (x++y) (x++y.map flip) (by simp) nonempty
  rw [h.1, h.2, List.map_append, map_twice, List.append_left_inj,
    List.append_right_inj, fixed_digits, fixed_digits]
  exact ⟨Iff.rfl,Iff.rfl⟩

private theorem center_path (u : List Digit) (middle : ∀ d ∈ u, d=Digit.center) :
    CollatzDescent.iterate 1 (word u).length = 1 ∧ Follows (word u) 1 := by
  have cv : u=u.map flip := (fixed_digits u).mpr middle
  have a := complementary u
  rw [← cv] at a
  have g := gap_add u.length
  have eq : 2^(word u).length*1 = 3^(ones (word u))*1 + offset (word u) := by
    rw [(sizes u).1, (sizes u).2, Nat.pow_mul, Nat.pow_mul, Nat.mul_one, Nat.mul_one]
    change 1024^u.length = 243^u.length + val u
    omega
  exact ((affine_iff _ 1 1).mp eq).symm

theorem accepted_start (u v : List Digit) (len : v.length=u.length) (pos : 0<u.length)
    (passes : (2^(word u ++ word v).length - 3^(ones (word u ++ word v))) ∣
      offset (word u ++ word v)) :
    Follows (word u ++ word v) 1 ∧ CollatzDescent.iterate 1 (word u ++ word v).length = 1 := by
  obtain ⟨rfl, mid⟩ := (accepted_words u v len pos).mp passes
  have path := center_path (u++u) (by simpa using mid)
  simpa [word] using path.symm

end CollatzCycleComparators
