import CollatzMultiplierWitness
import CollatzRecodingMath

/-!
# Linear memory at one finite cut for normalized odd multipliers

The meeting of 1 and a+1 in the source forces a translation between
two equal residual tables to have large 2-adic valuation. This works
whenever the two branch slopes disagree, including a parity-flipping
self-conjugacy if a ≥ 3. No multiplicative independence is required.
-/

namespace CollatzMultiplier

variable {a b N : Nat} {H : Nat → Nat}

private theorem count_bound (a p k : Nat) : oddCount a p k ≤ k := by
  induction k generalizing p with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have tail := ih (step a p)
    rw [oddCount]
    split <;> omega

/-- Fix a source prefix p and a target prefix y. Consuming the two
prefixes multiplies the remaining target data by b^s, with s counted
in the orientation determined by the first bit. -/
private theorem row_aux (tr : Translator a b N H) (ha : a%2=1) (hb : b%2=1)
    (k h p y : Nat) (room : k+h ≤ N) (ey : H p % 2^k = y % 2^k) :
    ∃ B : Nat, ∀ z w : Nat,
      H (p + 2^k*z) % 2^(k+h) = (y + 2^k*w) % 2^(k+h) →
      H (iterate a (p + 2^k*z) k) % 2^h =
        (B + b^(if H 0 % 2 = 0 then oddCount a p k else k - oddCount a p k) * w) % 2^h := by
  induction k generalizing p y with
  | zero =>
    refine ⟨y, fun z w eq => ?_⟩
    simpa [iterate, oddCount] using eq
  | succ k ih =>
    have parity : y % 2 = H 0 % 2 ↔ p % 2 = 0 := by
      have ey1 := congrArg (· % 2) ey
      dsimp only at ey1
      have d : 2 ∣ 2^(k+1) := ⟨2^k, Nat.pow_succ'⟩
      rw [Nat.mod_mod_of_dvd _ d, Nat.mod_mod_of_dvd _ d] at ey1
      rw [← ey1]
      simpa using tr.iso 1 (by omega) p 0
    have decomp :
        (if H 0 % 2 = 0 then oddCount a p (k+1) else k+1 - oddCount a p (k+1)) =
          (if H 0 % 2 = 0 then oddCount a (step a p) k else k - oddCount a (step a p) k)
          + (if y % 2 = 0 then 0 else 1) := by
      have := count_bound a (step a p) k
      rw [oddCount]
      split <;> split <;> split <;> omega
    have ey' : H (step a p) % 2^k = step b y % 2^k := by
      rw [tr.clock _ (by omega)]
      exact step_congr hb ey
    obtain ⟨B, rest⟩ := ih (step a p) (step b y) (by omega) ey'
    refine ⟨B, fun z w eq => ?_⟩
    rw [show k+1+h = k+h+1 by omega] at eq
    have next := (tr.clock (k+h) (by omega) _).trans (step_congr hb eq)
    have s (u : Nat) : 2^(k+1)*u = 2*(2^k*u) := by
      rw [Nat.pow_succ', Nat.mul_assoc]
    rw [s, s, step_add _ _ _ ha, step_add _ _ _ hb,
      Nat.mul_left_comm (if p % 2 = 0 then 1 else a),
      Nat.mul_left_comm (if y % 2 = 0 then 1 else b)] at next
    have pow : b^(if y % 2 = 0 then 0 else 1) = (if y % 2 = 0 then 1 else b) := by
      split <;> simp
    rw [iterate, s, step_add _ _ _ ha, Nat.mul_left_comm (if p % 2 = 0 then 1 else a),
      decomp, Nat.pow_add, pow, Nat.mul_assoc]
    exact rest _ _ next

/-- Balanced prefixes give the same target exponent in both orientations. -/
private theorem balanced_row (tr : Translator a b N H) (ha : a%2=1) (hb : b%2=1)
    (m h p : Nat) (room : 2*m+h ≤ N) (cnt : oddCount a p (2*m) = m) :
    ∃ B : Nat, ∀ z : Nat, H (iterate a (p + 2^(2*m)*z) (2*m)) % 2^h =
      (B + b^m * (H (p+2^(2*m)*z) / 2^(2*m) % 2^h)) % 2^h := by
  obtain ⟨B, aux⟩ := row_aux tr ha hb (2*m) h p (H p % 2^(2*m)) room (Nat.mod_mod _ _).symm
  refine ⟨B, fun z => ?_⟩
  have low : H (p + 2^(2*m)*z) % 2^(2*m) = H p % 2^(2*m) :=
    (tr.iso (2*m) (by omega) _ _).mpr (Nat.add_mul_mod_self_left _ _ _)
  have lift := aux z (H (p + 2^(2*m)*z) / 2^(2*m)) (by rw [← low, Nat.mod_add_div])
  rw [cnt, show 2*m - m = m by omega, show (if H 0 % 2 = 0 then m else m) = m by simp] at lift
  rw [lift, Nat.add_mod, Nat.add_mod B (_ * (_ % _)), Nat.mul_mod_mod]

private theorem smaller_mod {n h x y : Nat} (le : n ≤ h)
    (e : x % 2^h = y % 2^h) : x % 2^n = y % 2^n := by
  have d := Nat.pow_dvd_pow 2 le
  rw [← Nat.mod_mod_of_dvd x d, ← Nat.mod_mod_of_dvd y d, e]

/-- A nonzero difference of slopes modulo 2^(v+1) can cost at most
v bits when cancelling a product. -/
private theorem slope_cancel {n v c d E : Nat}
    (diff : c % 2^(v+1) ≠ d % 2^(v+1))
    (eq : c * E % 2^(n+v) = d * E % 2^(n+v)) : 2^n ∣ E := by
  induction n generalizing E with
  | zero => simp
  | succ n ih =>
    have even : E%2 = 0 := by
      apply Classical.byContradiction
      intro odd
      obtain ⟨u, _, inv⟩ := BooleanMachine.recoding_onto (v+1) E (by omega) 0 1
      rw [Nat.zero_add] at inv
      have sub := smaller_mod (show v+1 ≤ n+1+v by omega) eq
      have scale (x : Nat) : x*E*u % 2^(v+1) = x%2^(v+1) := by
        rw [Nat.mul_assoc, Nat.mul_mod, inv, ← Nat.mul_mod, Nat.mul_one]
      apply diff
      rw [← scale c, ← scale d, Nat.mul_mod, sub, ← Nat.mul_mod]
    obtain ⟨u, rfl⟩ := Nat.dvd_of_mod_eq_zero even
    rw [Nat.succ_add, Nat.pow_succ', Nat.mul_left_comm c, Nat.mul_left_comm d,
        Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at eq
    rw [Nat.pow_succ', Nat.mul_dvd_mul_iff_left (by decide)]
    exact ih (Nat.mul_left_cancel (by decide) eq)

/-- A translation symmetry must respect the two source mergers of
1 with a+1 and 1+2D with a+1+2aD. The parity orientation determines
whether the target displacements have factors b and a, or 1 and ba. -/
theorem translation_obstruction (tr : Translator a b N H) (ha : a%2=1) (hb : b%2=1)
    (n v D E : Nat) (room : n+v+1 ≤ N)
    (keep : H 1 % 2 ≠ 0 → b % 2^(v+1) ≠ a % 2^(v+1))
    (flip : H 1 % 2 = 0 → 1 % 2^(v+1) ≠ b*a % 2^(v+1))
    (move : ∀ x, H (x+D) % 2^(n+v+1) = (H x + E) % 2^(n+v+1)) :
    D % 2^n = 0 := by
  have many (x j : Nat) :
      H (x+j*D) % 2^(n+v+1) = (H x + j*E) % 2^(n+v+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc, move, ← Nat.add_assoc,
        Nat.add_mod, ih, ← Nat.add_mod]
  have ev : (a+1)%2 = 0 := by omega
  have merge (d : Nat) :
      step b (H (1+2*d)) % 2^(n+v) = step b (H (a+1+(2*a)*d)) % 2^(n+v) := by
    have base : step a 1 = step a (a+1) := by
      unfold step
      rw [if_neg (by decide : ¬ 1%2=0), if_pos ev, Nat.mul_one]
    have e : step a (1+2*d) = step a (a+1+(2*a)*d) := by
      rw [Nat.mul_assoc 2 a d, step_add _ _ _ ha, step_add _ _ _ ha,
        if_neg (by decide : ¬ 1%2=0), if_pos ev, Nat.one_mul, base]
    rw [← tr.clock _ (by omega), ← tr.clock _ (by omega), e]
  have base : step b (H 1) % 2^(n+v) = step b (H (a+1)) % 2^(n+v) := by
    simpa using merge 0
  have shift := merge D
  rw [step_congr hb (many 1 2), step_congr hb (many (a+1) (2*a)),
      Nat.mul_assoc 2 a E, step_add _ _ _ hb, step_add _ _ _ hb,
      Nat.add_mod, base, ← Nat.add_mod] at shift
  have opp : H 1 % 2 ≠ H (a+1) % 2 := fun e =>
    absurd ((tr.iso 1 (by omega) 1 (a+1)).mp e) (by omega)
  have de : 2^n ∣ E := by
    by_cases even : H 1 % 2 = 0
    · rw [if_pos even, if_neg (show H (a+1) % 2 ≠ 0 by omega), ← Nat.mul_assoc b a E] at shift
      apply slope_cancel (flip even)
      obtain ⟨i,j,e⟩ := Nat.mod_eq_mod_iff.mp shift
      exact Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩
    · rw [if_neg even, if_pos (show H (a+1) % 2 = 0 by omega), Nat.one_mul] at shift
      apply slope_cancel (keep even)
      obtain ⟨i,j,e⟩ := Nat.mod_eq_mod_iff.mp shift
      exact Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩
  have eq := smaller_mod (show n ≤ n+v+1 by omega) (move 0)
  rw [Nat.zero_add, Nat.add_mod, Nat.mod_eq_zero_of_dvd de, Nat.add_zero,
      Nat.mod_mod] at eq
  exact ((tr.iso n (by omega) D 0).mp eq).trans (Nat.zero_mod _)

/-- The source affine row visits every residue. Equal remaining
translation tables therefore give one symmetry on the entire width. -/
private theorem common_table (tr : Translator a b N H)
    (h c A D B C : Nat) (room : h ≤ N) (odd : c%2 = 1) (f : Nat → Nat)
    (first : ∀ z < 2^h, H (A+c*z) % 2^h = (B+f z) % 2^h)
    (second : ∀ z < 2^h, H (A+D+c*z) % 2^h = (C+f z) % 2^h) :
    ∃ E, ∀ x, H (x+D) % 2^h = (H x + E) % 2^h := by
  let E := C + 2^h - B%2^h
  have shift : (B+E) % 2^h = C % 2^h := by
    have := Nat.mod_lt B (Nat.two_pow_pos h)
    rw [← Nat.mod_add_mod]
    unfold E
    rw [Nat.add_sub_of_le (by omega), Nat.add_mod_right]
  refine ⟨E, fun x => ?_⟩
  obtain ⟨z, hz, e⟩ := BooleanMachine.recoding_onto h c odd A x
  have ed : (A+D+c*z) % 2^h = (x+D) % 2^h := by
    rw [Nat.add_right_comm, Nat.add_mod, e, ← Nat.add_mod]
  rw [← (tr.iso h room _ _).mpr ed, second z hz, Nat.add_mod (H x),
    ← (tr.iso h room _ _).mpr e, first z hz, ← Nat.add_mod,
    Nat.add_right_comm B, Nat.add_mod (B+E), shift, ← Nat.add_mod]

/-- A single cut with two freely chosen size parameters. The first
resolves every endpoint, and the second pays for the valuation of
the slope discrepancy (b-a when preserving parity, 1-ba otherwise).
The machine may be chosen separately at each total precision. -/
theorem lower_at (a b m n v : Nat) (ha : a%2=1) (hb : b%2=1) (big : 3 ≤ a)
    (size : a^m ≤ 2^n) (H : Nat → Nat) (tr : Translator a b (2*m+(n+v+1)) H)
    (keep : H 1 % 2 ≠ 0 → b % 2^(v+1) ≠ a % 2^(v+1))
    (flip : H 1 % 2 = 0 → 1 % 2^(v+1) ≠ b*a % 2^(v+1))
    (q : Nat) (save : Nat → Fin q) (finish : Fin q → Nat → Nat)
    (correct : ∀ p < 2^(2*m), ∀ z < 2^(n+v+1),
      finish (save p) z = H (p+2^(2*m)*z) / 2^(2*m) % 2^(n+v+1)) :
    2^m ≤ q := by
  let h := n+v+1
  obtain ⟨p, hp, inj⟩ := witness a m ha big
  have row (i : Fin (2^m)) : ∃ B, ∀ z < 2^h,
      H (iterate a (p i) (2*m) + a^m*z) % 2^h =
        (B + b^m * finish (save (p i)) z) % 2^h := by
    obtain ⟨B, e⟩ := balanced_row tr ha hb m h (p i) (Nat.le_refl _) (hp i).2.1
    refine ⟨B, fun z hz => ?_⟩
    have r := e z
    rw [iterate_lift a _ _ _ ha, (hp i).2.1] at r
    rw [correct _ (hp i).1 z hz]
    exact r
  have ordered (i j : Fin (2^m)) (same : save (p i) = save (p j))
      (le : iterate a (p i) (2*m) ≤ iterate a (p j) (2*m)) : i = j := by
    obtain ⟨D, diff⟩ := Nat.exists_eq_add_of_le le
    have bound := (hp j).2.2
    rw [diff] at bound
    obtain ⟨B, left⟩ := row i
    obtain ⟨C, right⟩ := row j
    rw [diff, ← same] at right
    have odd : a^m % 2 = 1 := by rw [Nat.pow_mod, ha]; simp
    obtain ⟨E, move⟩ := common_table tr h (a^m) (iterate a (p i) (2*m)) D B C
      (by unfold h; omega) odd (fun z => b^m * finish (save (p i)) z) left right
    have small := translation_obstruction tr ha hb n v D E (by omega) keep flip move
    rw [Nat.mod_eq_of_lt (show D < 2^n by omega)] at small
    exact inj (by dsimp only; omega)
  apply BooleanMachine.fin_le (fun i => save (p i))
  intro i j eq
  rcases Nat.le_total (iterate a (p i) (2*m)) (iterate a (p j) (2*m)) with le|le
  · exact ordered i j eq le
  · exact (ordered j i eq.symm le).symm

/-- Every pair of distinct positive odd multipliers (with a ≥ 3 on
the source side) has an obstruction at a width linear in m. -/
theorem lower (a b m : Nat) (ha : a%2=1) (hb : b%2=1) (big : 3 ≤ a) (ne : a ≠ b) :
    ∃ h : Nat, ∀ H : Nat → Nat, Translator a b (2*m+h) H →
      ∀ (q : Nat) (save : Nat → Fin q) (finish : Fin q → Nat → Nat),
      (∀ p < 2^(2*m), ∀ z < 2^h,
        finish (save p) z = H (p+2^(2*m)*z) / 2^(2*m) % 2^h) → 2^m ≤ q := by
  have size : a^m ≤ 2^(a*m) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
  refine ⟨a*m+b*a+1, fun H tr => lower_at a b m (a*m) (b*a) ha hb big size H tr ?_ ?_⟩
  · intro _
    have leA : a ≤ b*a := Nat.le_mul_of_pos_left _ (by omega)
    have leB : b ≤ b*a := Nat.le_mul_of_pos_right _ (by omega)
    have lt : b*a+1 < 2^(b*a+1) := Nat.lt_two_pow_self
    rw [Nat.mod_eq_of_lt (show b < 2^(b*a+1) by omega),
      Nat.mod_eq_of_lt (show a < 2^(b*a+1) by omega)]
    exact Ne.symm ne
  · intro _
    have leA : a ≤ b*a := Nat.le_mul_of_pos_left _ (by omega)
    have lt : b*a+1 < 2^(b*a+1) := Nat.lt_two_pow_self
    rw [Nat.mod_eq_of_lt (show 1 < 2^(b*a+1) by omega),
      Nat.mod_eq_of_lt (show b*a < 2^(b*a+1) by omega)]
    omega

end CollatzMultiplier
