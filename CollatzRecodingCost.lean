import CollatzRecodingWitness
import CollatzRecodingLift

/-!
# Memory cost of translating shortcut 3x+1 directly to 5x+1

A collision between two sections of a translator gives a translation
symmetry. The one-step merger of 1 and 4 rules out small translations.
All hypotheses concern finite widths. Both orientations of the low bit
are allowed, and the translator may be chosen afresh for each width.
-/

namespace BooleanMachine

open CollatzDescent CollatzDigitEnvelope

private theorem smaller_mod {n h a b : Nat} (le : n ≤ h)
    (e : a % 2^h = b % 2^h) : a % 2^n = b % 2^n := by
  have d := Nat.pow_dvd_pow 2 le
  rw [← Nat.mod_mod_of_dvd a d, ← Nat.mod_mod_of_dvd b d, e]

private theorem twice_cancel {n t : Nat} (e : (2*t) % 2^(n+1) = 0) :
    2^n ∣ t := by
  have d := Nat.dvd_of_mod_eq_zero e
  rwa [Nat.pow_succ', Nat.mul_dvd_mul_iff_left (by decide)] at d

/-- The even and odd preimages of 2 remain merged when displaced by
6D and 2D respectively. A translator would have to preserve both mergers. -/
theorem recoding_translation {N : Nat} {H : Nat → Nat} (tr : Translator N H)
    (n D E : Nat) (room : n+2 ≤ N)
    (move : ∀ x, H (x+D) % 2^(n+2) = (H x + E) % 2^(n+2)) :
    D % 2^n = 0 := by
  have many (x j : Nat) :
      H (x+j*D) % 2^(n+2) = (H x + j*E) % 2^(n+2) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc, move, ← Nat.add_assoc,
        Nat.add_mod, ih, ← Nat.add_mod]
  have merge (d : Nat) :
      step5 (H (1+2*d)) % 2^(n+1) = step5 (H (4+6*d)) % 2^(n+1) := by
    have e : step (1+2*d) = step (4+6*d) := by
      unfold step
      split <;> split <;> omega
    rw [← tr.clock _ (by omega), ← tr.clock _ (by omega), e]
  have base : step5 (H 1) % 2^(n+1) = step5 (H 4) % 2^(n+1) := merge 0
  have shift := merge D
  rw [step5_congr (many 1 2), step5_congr (many 4 6),
    show 6*E = 2*(3*E) by omega, step5_add, step5_add,
    Nat.add_mod, base, ← Nat.add_mod] at shift
  have opp : H 1 % 2 ≠ H 4 % 2 := fun e =>
    absurd ((tr.iso 1 (by omega) 1 4).mp e) (by decide)
  have de : 2^n ∣ E := by
    by_cases even : H 1 % 2 = 0
    · rw [if_pos even, if_neg (show H 4 % 2 ≠ 0 by omega)] at shift
      apply ((by decide : Nat.Coprime 2 7).pow_left n).dvd_of_dvd_mul_left
      apply twice_cancel
      obtain ⟨i,j,e⟩ := Nat.mod_eq_mod_iff.mp shift
      exact Nat.mod_eq_mod_iff.mpr ⟨j,i,by omega⟩ |>.trans (Nat.zero_mod _)
    · rw [if_neg even, if_pos (show H 4 % 2 = 0 by omega)] at shift
      apply twice_cancel
      obtain ⟨i,j,e⟩ := Nat.mod_eq_mod_iff.mp shift
      exact Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩ |>.trans (Nat.zero_mod _)
  have eq := smaller_mod (show n ≤ n+2 by omega) (move 0)
  rw [Nat.zero_add, Nat.add_mod, Nat.mod_eq_zero_of_dvd de, Nat.add_zero,
      Nat.mod_mod] at eq
  exact ((tr.iso n (by omega) D 0).mp eq).trans (Nat.zero_mod _)

/-- An odd slope permutes the h-bit words. Choose the low bit, then
solve the remaining problem after removing it. -/
theorem recoding_onto (h a : Nat) (odd : a % 2 = 1) (b x : Nat) :
    ∃ z < 2^h, (b+a*z) % 2^h = x % 2^h := by
  induction h generalizing b x with
  | zero => exact ⟨0, by decide, by simp [Nat.mod_one]⟩
  | succ h ih =>
    let t := if b%2 = x%2 then 0 else 1
    have low : (b+a*t)%2 = x%2 := by
      unfold t
      split <;> simp_all only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] <;> omega
    obtain ⟨z, hz, e⟩ := ih ((b+a*t)/2) (x/2)
    refine ⟨t+2*z, by rw [Nat.pow_succ']; unfold t; split <;> omega, ?_⟩
    rw [Nat.mul_add, Nat.mul_left_comm a 2, ← Nat.add_assoc, Nat.pow_succ',
      Nat.mod_mul, Nat.mod_mul (x := x), Nat.add_mul_mod_self_left, low,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2), e]

/-- If the same table works for two offsets at the same slope on both
sides, their difference must determine a global translation of H. -/
private theorem table_translation {N : Nat} {H : Nat → Nat} (tr : Translator N H)
    (h a A D B C : Nat) (room : h ≤ N) (odd : a%2 = 1) (f : Nat → Nat)
    (first : ∀ z < 2^h, H (A+a*z) % 2^h = (B+f z) % 2^h)
    (second : ∀ z < 2^h, H (A+D+a*z) % 2^h = (C+f z) % 2^h) :
    ∃ E, ∀ x, H (x+D) % 2^h = (H x + E) % 2^h := by
  let E := C + 2^h - B%2^h
  have shift : (B+E) % 2^h = C % 2^h := by
    have := Nat.mod_lt B (Nat.two_pow_pos h)
    rw [← Nat.mod_add_mod]
    unfold E
    rw [Nat.add_sub_of_le (by omega), Nat.add_mod_right]
  refine ⟨E, fun x => ?_⟩
  obtain ⟨z, hz, e⟩ := recoding_onto h a odd A x
  have ed : (A+D+a*z) % 2^h = (x+D) % 2^h := by
    rw [Nat.add_right_comm, Nat.add_mod, e, ← Nat.add_mod]
  rw [← (tr.iso h room _ _).mpr ed, second z hz, Nat.add_mod (H x),
    ← (tr.iso h room _ _).mpr e, first z hz, ← Nat.add_mod,
    Nat.add_right_comm B, Nat.add_mod (B+E), shift, ← Nat.add_mod]

/-- All offsets in a balanced row fit in n bits when 3^m ≤ 2^n.
A shared residual table with two spare bits then forces exact equality. -/
theorem recoding_separates {N : Nat} {H : Nat → Nat} (tr : Translator N H)
    (m n : Nat) (size : 3^m ≤ 2^n) (room : 2*m+(n+2) ≤ N)
    (p q : Nat) (hp : p < 2^(2*m)) (hq : q < 2^(2*m))
    (cp : oddCount p (2*m) = m) (cq : oddCount q (2*m) = m)
    (same : ∀ z < 2^(n+2),
      sectionAt H (2*m) (n+2) p z = sectionAt H (2*m) (n+2) q z) :
    iterate p (2*m) = iterate q (2*m) := by
  have one_way (u v : Nat) (hv : v < 2^(2*m))
      (cu : oddCount u (2*m) = m) (cv : oddCount v (2*m) = m)
      (agree : ∀ z < 2^(n+2),
        sectionAt H (2*m) (n+2) u z = sectionAt H (2*m) (n+2) v z)
      (le : iterate u (2*m) ≤ iterate v (2*m)) :
      iterate u (2*m) = iterate v (2*m) := by
    obtain ⟨D, diff⟩ := Nat.exists_eq_add_of_le le
    have bound := digit_envelope v (2*m) hv
    rw [cv, diff] at bound
    obtain ⟨B, left⟩ := recoding_lift tr (2*m) (n+2) u room (by rw [cu])
    obtain ⟨C, right⟩ := recoding_lift tr (2*m) (n+2) v room (by rw [cv])
    simp only [iterate_add_pow_mul, cu] at left
    simp only [iterate_add_pow_mul, cv, diff] at right
    obtain ⟨E, move⟩ := table_translation tr (n+2) (3^m) (iterate u (2*m)) D B C
      (by omega) (by rw [Nat.pow_mod]; simp)
      (fun z => 5^m * sectionAt H (2*m) (n+2) u z)
      (fun z _ => left z) (fun z hz => by rw [right, ← agree z hz])
    have small := recoding_translation tr n D E (by omega) move
    rw [Nat.mod_eq_of_lt (show D < 2^n by omega)] at small
    omega
  rcases Nat.le_total (iterate p (2*m)) (iterate q (2*m)) with le|le
  · exact one_way p q hq cp cq same le
  · exact (one_way q p hp cq cp (fun z hz => (same z hz).symm) le).symm

/-- Any memory representation of the section tables must distinguish
at least 2^m states. The decoder can depend arbitrarily on the width. -/
theorem recoding_memory {N : Nat} {H : Nat → Nat} (tr : Translator N H)
    (m n : Nat) (size : 3^m ≤ 2^n) (room : 2*m+(n+2) ≤ N)
    {State : Type} (save : Nat → State) (finish : State → Nat → Nat)
    (correct : ∀ p < 2^(2*m), ∀ z < 2^(n+2),
      finish (save p) z = sectionAt H (2*m) (n+2) p z) :
    ∃ f : Fin (2^m) → State, Function.Injective f := by
  obtain ⟨p, hp, inj⟩ := recoding_witness m
  refine ⟨fun i => save (p i), ?_⟩
  intro i j eq
  change save (p i) = save (p j) at eq
  apply inj
  apply recoding_separates tr m n size room _ _ (hp i).1 (hp j).1 (hp i).2 (hp j).2
  intro z hz
  rw [← correct _ (hp i).1 z hz, ← correct _ (hp j).1 z hz, eq]

private theorem fin_le {a b : Nat} (f : Fin a → Fin b) (inj : Function.Injective f) :
    a ≤ b := by
  induction a generalizing b with
  | zero => omega
  | succ a ih =>
    let v := f (Fin.last a)
    have avoid (i : Fin a) : (f i.castSucc).val ≠ v.val := by
      intro eq
      have clash := congrArg Fin.val (inj (show f i.castSucc = f (Fin.last a) from Fin.ext eq))
      simp only [Fin.val_castSucc, Fin.val_last] at clash
      omega
    let g (i : Fin a) : Fin (b-1) :=
      ⟨if (f i.castSucc).val < v.val then (f i.castSucc).val else (f i.castSucc).val-1,
       by have := avoid i; split <;> omega⟩
    have one : Function.Injective g := by
      intro i j e
      have same := congrArg Fin.val e
      dsimp only [g] at same
      have ai := avoid i
      have aj := avoid j
      have eq : f i.castSucc = f j.castSucc := by
        apply Fin.ext
        split at same <;> split at same <;> omega
      exact Fin.ext (congrArg (@Fin.val (a+1)) (inj eq))
    have := ih g one
    have := v.isLt
    omega

/-- At width 4m+2 even a bespoke, nonuniform encoder needs m bits of
memory after 2m input bits. This is a bit bound, not 2^m bits. -/
theorem recoding_bits (m r : Nat) {H : Nat → Nat} (tr : Translator (4*m+2) H)
    (save : Nat → Fin (2^r)) (finish : Fin (2^r) → Nat → Nat)
    (correct : ∀ p < 2^(2*m), ∀ z < 2^(2*m+2),
      finish (save p) z = sectionAt H (2*m) (2*m+2) p z) :
    m ≤ r := by
  have sz : 3^m ≤ 2^(2*m) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  obtain ⟨f, inj⟩ := recoding_memory tr m (2*m) sz (by omega) save finish correct
  exact Nat.le_of_not_lt (fun lt => Nat.not_lt_of_ge (fin_le f inj)
    (Nat.pow_lt_pow_right (by decide) lt))

end BooleanMachine
