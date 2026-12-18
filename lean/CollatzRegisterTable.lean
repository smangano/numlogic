import Std

/-!
# A register instruction table as a generalized Collatz map

For D positive and 0 ≤ r < D, encode a label r and a positive payload v
as D·(v−1)+r. With distinct prime factors p for the registers, the exponent
of p in v is the register value. Multiplication increments that exponent.
The nonzero branch divides only after a divisibility test.

The theorem concerns the affine form of this encoding, for all inputs
including payloads with additional prime factors. It does not assert that
a particular computation has been compiled into a register program.
-/

namespace CollatzRegisterTable

inductive Instr where
  | halt
  | jump (target : Nat)
  | inc (p target : Nat)
  | dec (p yes no : Nat)
  deriving Repr, DecidableEq

/-- A positive payload v occupies quotient v−1. -/
def encode (D label v : Nat) : Nat := D * (v-1) + label

/-- Only divisibility tests require a factor of the common period.
Zero parameters, unused in prime-register encodings, are read as one. -/
def Instr.divisor : Instr → Nat
  | .dec p _ _ => max p 1
  | _ => 1

theorem Instr.divisor_pos (i : Instr) : 0 < i.divisor := by
  cases i <;> simp [divisor]
  exact Nat.le_max_right _ _

/-- The yes branch of dec is the nonzero-register branch. -/
def Instr.run (i : Instr) (D v : Nat) : Nat :=
  match i with
  | .halt => 0
  | .jump target => encode D target v
  | .inc p target => encode D target (max p 1 * v)
  | .dec p yes no =>
    if v % max p 1 = 0 then encode D yes (v / max p 1)
    else encode D no v

/-- For D positive the program is queried only at labels 0,…,D−1.
The affine-table property does not need a restriction on jump targets. -/
def step (D : Nat) (program : Nat → Instr) (n : Nat) : Nat :=
  (program (n%D)).run D (n/D+1)

theorem step_zero (D : Nat) (program : Nat → Instr) (stop : program 0 = .halt) :
    step D program 0 = 0 := by
  simp [step, stop, Instr.run]

theorem encode_decode (D n : Nat) : encode D (n%D) (n/D+1) = n := by
  unfold encode
  rw [Nat.add_sub_cancel, Nat.add_comm, Nat.mod_add_div]

theorem step_encode (D : Nat) (program : Nat → Instr) (r v : Nat)
    (label : r < D) (pos : 0 < v) :
    step D program (encode D r v) = (program r).run D v := by
  have hd : 0 < D := by omega
  unfold step encode
  rw [Nat.add_comm (D * _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt label,
    Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt label, Nat.zero_add, Nat.sub_add_cancel pos]

private theorem encode_shift (D r v L q : Nat) (pos : 0 < v) :
    encode D r (v + L*q) = encode D r v + D*L*q := by
  unfold encode
  rw [Nat.sub_add_comm pos, Nat.mul_add, Nat.mul_assoc D L]
  ac_rfl

/-- The affine lift through one instruction, with one slope for every
quotient q on a fixed residue. -/
theorem Instr.affine (i : Instr) (D v L : Nat) (pos : 0 < v) (period : i.divisor ∣ L) :
    ∃ c : Nat, ∀ q : Nat, i.run D (v + L*q) = i.run D v + c*q := by
  cases i with
  | halt => exact ⟨0, by simp [run]⟩
  | jump r => exact ⟨D*L, fun q => encode_shift D r v L q pos⟩
  | inc p r =>
    refine ⟨D * (max p 1 * L), fun q => ?_⟩
    have gain : 0 < max p 1 := Nat.le_max_right _ _
    simp only [run, Nat.mul_add, ← Nat.mul_assoc (max p 1) L q]
    exact encode_shift _ _ _ _ _ (Nat.mul_pos gain pos)
  | dec p yes no =>
    have hp : 0 < max p 1 := Nat.le_max_right _ _
    change max p 1 ∣ L at period
    obtain ⟨h, rfl⟩ := period
    by_cases divisible : v % max p 1 = 0
    · have quotient : 0 < v / max p 1 := (Nat.le_div_iff_mul_le hp).mpr (by
        rw [Nat.one_mul]
        exact Nat.le_of_dvd pos (Nat.dvd_of_mod_eq_zero divisible))
      refine ⟨D*h, fun q => ?_⟩
      simp only [run, Nat.mul_assoc (max p 1) h q, Nat.add_mul_mod_self_left,
        divisible, ↓reduceIte, Nat.add_mul_div_left _ _ hp]
      exact encode_shift _ _ _ _ _ quotient
    · refine ⟨D * (max p 1 * h), fun q => ?_⟩
      simp only [run, Nat.mul_assoc (max p 1) h q, Nat.add_mul_mod_self_left,
        if_neg divisible]
      rw [← Nat.mul_assoc (max p 1) h q]
      exact encode_shift _ _ _ _ _ pos

/-- Any common multiple L of the test factors in the first D instructions
gives period D·L. We may take the intercept to be the actual image of a. -/
theorem affine_of_common_multiple (D : Nat) (program : Nat → Instr) (L : Nat)
    (hd : 0 < D) (common : ∀ r < D, (program r).divisor ∣ L) (a : Nat) :
    ∃ c : Nat, ∀ q : Nat,
      step D program (a + D*L*q) = step D program a + c*q := by
  obtain ⟨c, law⟩ := (program (a%D)).affine D (a/D+1) L (Nat.succ_pos _)
    (common _ (Nat.mod_lt _ hd))
  refine ⟨c, fun q => ?_⟩
  unfold step
  rw [Nat.mul_assoc D L q, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hd,
    Nat.add_right_comm (a/D) (L*q) 1]
  exact law q

/-- A computable choice of common multiple. Repeating a test factor in
this product may give a larger period than necessary. -/
def factorProduct (program : Nat → Instr) : Nat → Nat
  | 0 => 1
  | D+1 => factorProduct program D * (program D).divisor

theorem factorProduct_pos (program : Nat → Instr) (D : Nat) :
    0 < factorProduct program D := by
  induction D with
  | zero => exact Nat.zero_lt_one
  | succ D ih => exact Nat.mul_pos ih (program D).divisor_pos

theorem divisor_dvd_product (program : Nat → Instr) (D r : Nat) (label : r < D) :
    (program r).divisor ∣ factorProduct program D := by
  induction D with
  | zero => omega
  | succ D ih =>
    rw [factorProduct]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ label) with rfl | lt
    · exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_mul_right_of_dvd (ih lt) _

theorem is_table (D : Nat) (program : Nat → Instr) (hd : 0 < D) :
    ∃ d : Nat, 0 < d ∧ ∀ a < d, ∃ b c : Nat, ∀ q : Nat,
      step D program (a+d*q) = b+c*q := by
  refine ⟨D * factorProduct program D, Nat.mul_pos hd (factorProduct_pos program D),
    fun a _ => ⟨step D program a, ?_⟩⟩
  exact affine_of_common_multiple D program _ hd (divisor_dvd_product program D) a

/-! ## Reading register values

For positive payloads the exponent search always stops before v+1.
The factor p need not be prime if the other register factors are
coprime to it. Extra payload factors need no separate treatment. -/

private def search (p v : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if p^(k+1) ∣ v then k+1 else search p v k

def value (p v : Nat) : Nat := search p v v

private theorem search_spec (p v k : Nat) (limit : ¬ p^(k+1) ∣ v) :
    p^search p v k ∣ v ∧ ¬ p^(search p v k+1) ∣ v := by
  induction k with
  | zero => exact ⟨by simp [search], limit⟩
  | succ k ih =>
    rw [search]
    split
    · exact ⟨by assumption, limit⟩
    · exact ih (by assumption)

theorem value_spec (p v : Nat) (hp : 1 < p) (hv : 0 < v) :
    p^value p v ∣ v ∧ ¬ p^(value p v+1) ∣ v := by
  apply search_spec
  intro divides
  have tooLarge : v < p^(v+1) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.le_trans (Nat.pow_le_pow_left hp _) (Nat.pow_le_pow_right (by omega) (by omega)))
  exact Nat.not_lt_of_ge (Nat.le_of_dvd hv divides) tooLarge

private theorem value_eq (p v k : Nat) (hp : 1 < p) (hv : 0 < v)
    (divides : p^k ∣ v) (maximal : ¬ p^(k+1) ∣ v) : value p v = k := by
  obtain ⟨lo, hi⟩ := value_spec p v hp hv
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun h => maximal (Nat.dvd_trans (Nat.pow_dvd_pow p h) lo))
  · exact Nat.le_of_not_gt (fun h => hi (Nat.dvd_trans (Nat.pow_dvd_pow p h) divides))

theorem test_register (p v : Nat) (hp : 1 < p) (hv : 0 < v) :
    v % p = 0 ↔ 0 < value p v := by
  obtain ⟨lo, hi⟩ := value_spec p v hp hv
  rw [← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro divides
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, Nat.zero_add, Nat.pow_one] at hi
    exact hi divides
  · intro live
    have := Nat.dvd_trans (Nat.pow_dvd_pow p (show 1 ≤ value p v from live)) lo
    rwa [Nat.pow_one] at this

/-- Increment the selected register and leave every coprime register alone. -/
theorem increment (r p v : Nat) (hr : 1 < r) (hp : 1 < p) (hv : 0 < v)
    (factor : r = p ∨ r.Coprime p) :
    value r (p*v) = value r v + (if r = p then 1 else 0) := by
  obtain ⟨lo, hi⟩ := value_spec r v hr hv
  have pos : 0 < p := by omega
  apply value_eq _ _ _ hr (Nat.mul_pos pos hv)
  · split
    · next eq =>
        subst r
        rw [Nat.pow_succ']
        exact Nat.mul_dvd_mul_left p lo
    · exact Nat.dvd_mul_left_of_dvd lo p
  · split
    · next eq =>
        subst r
        rw [Nat.pow_succ', Nat.mul_dvd_mul_iff_left pos]
        exact hi
    · next different =>
        have cop := factor.resolve_left different
        exact fun dvd => hi ((cop.pow_left _).dvd_of_dvd_mul_left dvd)

/-- The successful branch decrements exactly the selected register. -/
theorem decrement (r p v : Nat) (hr : 1 < r) (hp : 1 < p) (hv : 0 < v)
    (factor : r = p ∨ r.Coprime p) (yes : v % p = 0) :
    value r v = value r (v/p) + (if r = p then 1 else 0) := by
  have dvd := Nat.dvd_of_mod_eq_zero yes
  have pos := Nat.div_pos (Nat.le_of_dvd hv dvd) (show 0 < p by omega)
  have inc := increment r p (v/p) hr hp pos factor
  rwa [Nat.mul_div_cancel' dvd] at inc

end CollatzRegisterTable
