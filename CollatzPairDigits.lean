import CollatzBalancedPairs

/-!
# Testing an aligned pair from the opposite radix

Use u = (x-1)/2 at an odd state x. A group is three bits or two trits.
Lists are least significant group first. The sum of base-9 groups
detects the outgoing row, and the alternating sum of base-8 groups
detects the incoming row. The updates below hold at every width.
-/

namespace CollatzPairDigits

open CollatzDescent CollatzDyadicGuard CollatzBalancedPairs

/-- Low k groups, including zero padding. -/
def groups (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => x%b :: groups b k (x/b)

def value (b : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + b * value b ds

theorem extend (b k x : Nat) :
    groups b (k+1) x = groups b k x ++ [x / b^k % b] := by
  induction k generalizing x with
  | zero => simp [groups]
  | succ k ih =>
    rw [groups, ih, Nat.div_div_eq_div_mul, Nat.pow_succ']
    rfl

theorem readback (b k x : Nat) :
    value b (groups b k x) + b^k * (x / b^k) = x := by
  induction k generalizing x with
  | zero => simp [value, groups]
  | succ k ih =>
    simp only [groups, value, Nat.pow_succ' (m := b) (n := k), ← Nat.div_div_eq_div_mul,
      Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, ih]
    exact Nat.mod_add_div x b

theorem exact_groups {b k x : Nat} (hx : x < b^k) :
    value b (groups b k x) = x := by
  simpa [Nat.div_eq_of_lt hx] using readback b k x

/-- The eight-state test on trit pairs. -/
def tritSum (ds : List Nat) : Nat := ds.sum % 8

/-- The nine-state test on bit triples. Subtraction stays in the
naturals because each recursive result is already reduced modulo 9. -/
def bitAlt : List Nat → Nat
  | [] => 0
  | d :: ds => (d + 9 - bitAlt ds) % 9

theorem tritSum_correct (ds : List Nat) :
    tritSum ds = value 9 ds % 8 := by
  unfold tritSum
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [List.sum_cons, value]; omega

theorem bitAlt_correct (ds : List Nat) :
    bitAlt ds = value 8 ds % 9 := by
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [bitAlt, ih, value]; omega

/-- Increment the ternary precision by two trits at the high end. -/
theorem tritSum_extend (ds : List Nat) (d : Nat) :
    tritSum (ds ++ [d]) = (tritSum ds + d) % 8 := by
  simp only [tritSum, List.sum_append, List.sum_cons, List.sum_nil]
  omega

/-- Increment the binary precision by three bits at the high end.
Only the parity of the old width and the previous residue are needed. -/
theorem bitAlt_extend (ds : List Nat) (d : Nat) :
    bitAlt (ds ++ [d]) =
      if ds.length % 2 = 0 then (bitAlt ds + d) % 9
      else (bitAlt ds + 9 - d % 9) % 9 := by
  induction ds with
  | nil => simp [bitAlt]
  | cons a ds ih =>
    have bound : bitAlt ds < 9 := by rw [bitAlt_correct]; omega
    rw [List.cons_append, bitAlt, ih, List.length_cons, bitAlt]
    split <;> split <;> omega

/-- This is the genuine three-clock test. Zero codes gaps (1,2)
and one codes (2,1). The endpoint is odd in either case. -/
def Pair (u v d : Nat) : Prop :=
  d ≤ 1 ∧ run step (2*u+1) 1 % 2 + d = 1 ∧
    run step (2*u+1) 2 % 2 = d ∧ run step (2*u+1) 3 = 2*v+1

theorem pair_iff (u v d : Nat) :
    Pair u v d ↔ d ≤ 1 ∧ 8*v = 9*u+3+d := by
  constructor
  · rintro ⟨bit,h₁,h₂,h₃⟩
    refine ⟨bit, ?_⟩
    have first : step (2*u+1) = 3*u+2 := by
      rw [step, if_neg (by omega)]
      omega
    simp only [run, first] at h₁ h₂ h₃
    rcases (show d = 0 ∨ d = 1 by omega) with e|e
    · rw [step, if_pos (by omega), step, if_neg (by omega)] at h₃
      rw [step, if_neg (by omega)] at h₂
      omega
    · rw [step, if_neg (by omega), step, if_pos (by omega)] at h₃
      rw [step, if_pos (by omega)] at h₂
      omega
  · rintro ⟨bit, link⟩
    obtain ⟨p,q,r,_⟩ := realize_pair (u+3) (v+3) d (by omega) bit (by omega)
    rw [show 2*(u+3)-5 = 2*u+1 by omega] at p q r
    exact ⟨bit,p,q,by omega⟩

/-- With the branch known, the high quotients agree exactly. -/
theorem matching (u v d : Nat) :
    Pair u v d ↔ d ≤ 1 ∧ u%8+d = 5 ∧ v%9+d = 6 ∧ u/8 = v/9 := by
  rw [pair_iff]
  omega

/-- The forward branch can be read from the ternary digits alone. -/
theorem future {u k d : Nat} (hu : u < 9^k) :
    (∃ v, Pair u v d) ↔ d ≤ 1 ∧ tritSum (groups 9 k u) + d = 5 := by
  rw [tritSum_correct, exact_groups hu]
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨bit,digit,_⟩ := (matching u v d).mp h
    exact ⟨bit,digit⟩
  · rintro ⟨bit,digit⟩
    exact ⟨9*(u/8)+6-d, (matching _ _ _).mpr (by omega)⟩

/-- The incoming branch can be read from the binary digits alone. -/
theorem past {v k d : Nat} (hv : v < 8^k) :
    (∃ u, Pair u v d) ↔ d ≤ 1 ∧ bitAlt (groups 8 k v) + d = 6 := by
  rw [bitAlt_correct, exact_groups hv]
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨bit,_,digit,_⟩ := (matching u v d).mp h
    exact ⟨bit,digit⟩
  · rintro ⟨bit,digit⟩
    exact ⟨8*(v/9)+5-d, (matching _ _ _).mpr (by omega)⟩

/-- Exact agreement of the two representations is stronger than
compatibility of two residues. D and E are the newly appended high parts,
above b binary groups and t ternary groups of the same old integer. -/
theorem common_extension (u b t D E : Nat) :
    u + 8^b * D = u + 9^t * E ↔ ∃ k, D = 9^t * k ∧ E = 8^b * k := by
  constructor
  · intro eq
    have h := Nat.add_left_cancel eq
    have cop : Nat.Coprime (9^t) (8^b) := (show Nat.Coprime 9 8 by decide).pow t b
    obtain ⟨k,hk⟩ := cop.dvd_of_dvd_mul_left (show 9^t ∣ 8^b * D from ⟨E,h⟩)
    refine ⟨k,hk, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := t) (by decide : 0 < 9)) ?_⟩
    rw [← h,hk,Nat.mul_left_comm]
  · rintro ⟨k,rfl,rfl⟩
    rw [Nat.mul_left_comm]

/-- Once even one trit pair is present, adding only one more bit
triple cannot give another common integer, whatever the new trit count. -/
theorem no_short_extension {u b t D E : Nat} (ht : 0 < t) (hd : D < 8)
    (same : u + 8^b * D = u + 9^t * E) : D = 0 ∧ E = 0 := by
  obtain ⟨k,rfl,rfl⟩ := (common_extension u b t D E).mp same
  by_cases hk : k = 0
  · simp [hk]
  · have lo : 9^1 ≤ 9^t := Nat.pow_le_pow_right (by decide) ht
    have := Nat.le_mul_of_pos_right (9^t) (Nat.pos_of_ne_zero hk)
    omega

/-- At a cut admitting both an incoming and an outgoing aligned pair,
the two tests single out exactly four residues modulo 72. -/
theorem cut (u : Nat) :
    ((∃ z d, Pair z u d) ∧ (∃ v e, Pair u v e)) ↔
    u%72 = 5 ∨ u%72 = 60 ∨ u%72 = 68 ∨ u%72 = 69 := by
  have incoming : (∃ z d, Pair z u d) ↔ u%9 = 5 ∨ u%9 = 6 := by
    constructor
    · rintro ⟨z,d,h⟩
      obtain ⟨_,_,_,_⟩ := (matching _ _ _).mp h
      omega
    · intro h
      exact ⟨8*(u/9)+u%9-1,6-u%9, (matching _ _ _).mpr (by omega)⟩
  have outgoing : (∃ v e, Pair u v e) ↔ u%8 = 4 ∨ u%8 = 5 := by
    constructor
    · rintro ⟨v,e,h⟩
      obtain ⟨_,_,_,_⟩ := (matching _ _ _).mp h
      omega
    · intro h
      exact ⟨9*(u/8)+u%8+1,5-u%8, (matching _ _ _).mpr (by omega)⟩
  rw [incoming,outgoing,← Nat.mod_mod_of_dvd u (by decide : 9 ∣ 72),
    ← Nat.mod_mod_of_dvd u (by decide : 8 ∣ 72)]
  omega

end CollatzPairDigits
