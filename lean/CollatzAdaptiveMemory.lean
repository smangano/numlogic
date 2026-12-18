import CollatzTiltedDelay
import CollatzAdaptiveProbe
import CollatzAdaptiveSeparation

/-!
# Different live low-bit prefixes have different continuation tests

Only a Boolean answer is observable: has the balance stayed positive
through the clock corresponding to the bits read? Probing all extensions
recovers the current score, and along two surviving branches recovers
enough future parities to distinguish the original parameter prefixes.
The argument does not require an automaton that outputs the parities.
-/

namespace CollatzAdaptiveMemory

open CollatzAdaptiveProbe
open CollatzDescent CollatzRunDescent CollatzTiltedFamily CollatzTiltedSparse

private theorem cancel_offset (u v w m : Nat)
    (eq : (u+w)%m = (v+w)%m) : u%m = v%m := by
  obtain ⟨i, j, e⟩ := Nat.mod_eq_mod_iff.mp eq
  exact Nat.mod_eq_mod_iff.mpr ⟨i, j, by omega⟩

private theorem cancel_factor (u v c m : Nat) (cop : Nat.Coprime m c)
    (eq : (c*u)%m = (c*v)%m) : u%m = v%m := by
  have le_case (x y : Nat) (le : x ≤ y) (e : (c*x)%m = (c*y)%m) : x%m = y%m := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.mul_add, Nat.add_comm (c*x) (c*d)] at e
    have multiple : m ∣ c*d := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      have h := cancel_offset (c*d) 0 (c*x) m (by rwa [Nat.zero_add, eq_comm])
      simpa using h
    obtain ⟨s, rfl⟩ := cop.dvd_of_dvd_mul_left multiple
    rw [Nat.add_mul_mod_self_left]
  rcases Nat.le_total u v with le|le
  · exact le_case u v le eq
  · exact (le_case v u le eq.symm).symm

/-- Two identical pairs of observed suffixes force a congruence between
the four original seeds. The two old states cancel, and the common
multiplier is a power of three, hence invertible at every binary width. -/
private theorem mixed_equal (t k l q p u : Nat)
    (count : oddCount (seed k) (t+2) = oddCount (seed l) (t+2))
    (hq : iterate (seed (k+2^t*q)) (t+2) % 2^u =
      iterate (seed (l+2^t*q)) (t+2) % 2^u)
    (hp : iterate (seed (k+2^t*p)) (t+2) % 2^u =
      iterate (seed (l+2^t*p)) (t+2) % 2^u) :
    (seed (k+2^t*q) + seed (l+2^t*p)) % 2^(t+2+u) =
      (seed (k+2^t*p) + seed (l+2^t*q)) % 2^(t+2+u) := by
  obtain ⟨a, ka⟩ := seed_shift k t q
  obtain ⟨b, lb⟩ := seed_shift l t q
  obtain ⟨c, kc⟩ := seed_shift k t p
  obtain ⟨d, ld⟩ := seed_shift l t p
  rw [ka, lb, iterate_add_pow_mul, iterate_add_pow_mul, count] at hq
  rw [kc, ld, iterate_add_pow_mul, iterate_add_pow_mul, count] at hp
  obtain ⟨i, j, qi⟩ := Nat.mod_eq_mod_iff.mp hq
  obtain ⟨v, w, pi⟩ := Nat.mod_eq_mod_iff.mp hp
  have diff : (a+d) % 2^u = (c+b) % 2^u := by
    apply cancel_factor _ _ (3^oddCount (seed l) (t+2)) _
      (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _)
    apply Nat.mod_eq_mod_iff.mpr
    refine ⟨i+w, j+v, ?_⟩
    rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul]
    omega
  rw [ka, ld, kc, lb, Nat.pow_add 2 (t+2) u,
      Nat.add_add_add_comm (seed k) _ (seed l), Nat.add_add_add_comm (seed k) _ (seed l),
      ← Nat.mul_add, ← Nat.mul_add]
  rw [Nat.add_mod, Nat.add_mod (seed k + seed l), Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, diff]


private theorem same_lift (t k l n q : Nat) {H h : Nat} (eq : Agree t k l H)
    (room : n+h ≤ H) : Agree (t+n) (k+2^t*q) (l+2^t*q) h := by
  intro d v le
  have h := eq (n+d) (q+2^n*v) (by omega)
  rwa [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.add_assoc t,
    ← Nat.add_assoc k, ← Nat.add_assoc l] at h

private theorem earlier (t k d : Nat) (ok : Live t k) (le : d ≤ t) : Live d k := by
  rintro ⟨j, pos, len, b⟩
  exact ok ⟨j, pos, by omega, b⟩

/-- From the survival predicate alone, probe after every surviving
extension. The successive recovered counts determine the parity word. -/
private theorem same_suffix (t k l q u : Nat) (eq : Agree t k l (t+2*u+2))
    (survive : Live (t+u) (k+2^t*q)) :
    iterate (seed (k+2^t*q)) (t+2) % 2^u =
      iterate (seed (l+2^t*q)) (t+2) % 2^u := by
  have counts (i : Nat) (le : i ≤ u) :
      oddCount (seed (k+2^t*q)) (t+2+i) = oddCount (seed (l+2^t*q)) (t+2+i) := by
    have left := earlier _ _ (t+i) survive (by omega)
    rw [show t+2+i = t+i+2 by omega]
    exact same_count _ _ _ left ((eq i q (by omega)).mp left) (same_lift t k l i q eq (by omega))
  apply parity_prefix_injective
  intro i hi
  rw [← iterate_add_steps, ← iterate_add_steps]
  have old := counts i (by omega)
  have next := counts (i+1) hi
  rw [← Nat.add_assoc (t+2) i 1, oddCount_add_steps _ (t+2+i) 1,
      oddCount_add_steps (seed (l+2^t*q)) (t+2+i) 1, old] at next
  simp only [oddCount_succ _ 0, oddCount_zero, Nat.add_zero] at next
  split at next <;> split at next <;> omega

private theorem strict (t k : Nat) (h : Live t k) :
    7*(t+2) < 13*oddCount (seed k) (t+2) := by
  exact Nat.lt_of_not_ge fun le => h ⟨t+2, by omega, Nat.le_refl _, le⟩

/-- Each surviving node has a surviving child that raises the score by six. -/
theorem odd_child (t k : Nat) (h : Live t k) :
    ∃ b < 2, Live (t+1) (k+2^t*b) ∧
      oddCount (seed (k+2^t*b)) (t+1+2) = oddCount (seed k) (t+2) + 1 := by
  obtain ⟨b, low, odd⟩ : ∃ b < 2, iterate (seed (k+2^t*b)) (t+2) % 2 ≠ 0 := by
    by_cases zero : iterate (seed k) (t+2) % 2 = 0
    · have flipBit := flip t k
      exact ⟨1, by decide, by rw [Nat.mul_one]; omega⟩
    · exact ⟨0, by decide, by simpa using zero⟩
  have count : oddCount (seed (k+2^t*b)) (t+1+2) = oddCount (seed k) (t+2) + 1 := by
    rw [show t+1+2 = t+2+1 by omega, oddCount_add_steps _ (t+2) 1,
        counts_lift t k b _ (Nat.le_refl _), oddCount_succ _ 0, if_neg odd, oddCount_zero]
  refine ⟨b, low, ?_, count⟩
  rintro ⟨j, pos, len, bad⟩
  by_cases early : j ≤ t+2
  · rw [counts_lift _ _ _ _ early] at bad
    exact h ⟨j, pos, early, bad⟩
  · rw [show j = t+1+2 by omega, count] at bad
    have := strict t k h
    omega

theorem odd_extension (t k n : Nat) (h : Live t k) :
    ∃ q < 2^n, Live (t+n) (k+2^t*q) ∧
      oddCount (seed (k+2^t*q)) (t+n+2) = oddCount (seed k) (t+2) + n := by
  induction n with
  | zero => exact ⟨0, by decide, by simpa using h, by simp⟩
  | succ n ih =>
    obtain ⟨q, lo, live, count⟩ := ih
    obtain ⟨b, bit, survives, more⟩ := odd_child (t+n) _ live
    refine ⟨q+2^n*b, ?_, ?_⟩
    · rw [Nat.pow_succ]
      have bound := Nat.mul_le_mul_left (2^n) (by omega : b ≤ 1)
      rw [Nat.mul_one] at bound
      omega
    · rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.add_assoc k,
          ← Nat.add_assoc t n 1, ← Nat.add_assoc (oddCount _ _)]
      rw [count] at more
      exact ⟨survives, more⟩

private theorem both_extensions (t k : Nat) (h : Live t k)
    (slack : 7*(t+1+2) < 13*oddCount (seed k) (t+2)) (b : Nat) :
    ∃ q, q%2 = b%2 ∧ Live (t+(t+5)) (k+2^t*q) := by
  have firstStep := live_of_slack t k 1 b h slack
  obtain ⟨p, _, ok, _⟩ := odd_extension _ _ (t+4) firstStep
  refine ⟨b+2*p, by omega, ?_⟩
  rw [show t+(t+5) = t+1+(t+4) by omega, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ,
      ← Nat.add_assoc k]
  exact ok

private theorem distinguish_slack (t k l : Nat) (kl : k < l) (lt : l < 2^t)
    (hk : Live t k) (hl : Live t l)
    (slack : 7*(t+1+2) < 13*oddCount (seed k) (t+2)) : ¬ Agree t k l (t+2*(t+5)+2) := by
  intro eq
  obtain ⟨q, even, left⟩ := both_extensions t k hk slack 0
  obtain ⟨p, odd, right⟩ := both_extensions t k hk slack 1
  have count := same_count t k l hk hl (fun n q len => eq n q (by omega))
  have first := same_suffix _ _ _ _ _ eq left
  have second := same_suffix _ _ _ _ _ eq right
  by_cases order : q < p
  · exact CollatzAdaptiveSeparation.mixed_distinct t k l q p kl lt order (by omega)
      (mixed_equal _ _ _ _ _ _ count first second)
  · exact CollatzAdaptiveSeparation.mixed_distinct t k l p q kl lt (by omega) (by omega)
      (mixed_equal _ _ _ _ _ _ count second first)

/-- At any fixed level, two different live parameter prefixes cannot be
merged by a deterministic procedure that answers all future survival tests. -/
theorem distinguish (t k l : Nat) (kl : k < l) (lt : l < 2^t)
    (hk : Live t k) : ¬ Agree t k l (3*t+20) := by
  intro eq
  obtain ⟨q, low, live, count⟩ := odd_extension t k 2 hk
  have bound : l+2^t*q < 2^(t+2) := by
    have := Nat.mul_le_mul_left (2^t) (show q ≤ 3 by omega)
    rw [Nat.pow_add, show (2:Nat)^2 = 4 by decide]
    omega
  have slack : 7*(t+2+1+2) < 13*oddCount (seed (k+2^t*q)) (t+2+2) := by
    have := strict _ _ hk
    omega
  exact distinguish_slack (t+2) _ _ (Nat.add_lt_add_right kl _) bound live
    ((eq 2 q (by omega)).mp live) slack (same_lift t k l 2 q eq (by omega))

/-- It suffices to test suffixes of n bits. The definition of Agree also
allows leading bits above position n, which do not alter the test. -/
theorem finite_suffix (t k l : Nat) (kl : k < l) (lt : l < 2^t)
    (hk : Live t k) :
    ∃ n q : Nat, n ≤ 3*t+20 ∧ q < 2^n ∧
      ¬ (Live (t+n) (k+2^t*q) ↔ Live (t+n) (l+2^t*q)) := by
  by_cases hit : ∃ n q : Nat, n ≤ 3*t+20 ∧ q < 2^n ∧
      ¬ (Live (t+n) (k+2^t*q) ↔ Live (t+n) (l+2^t*q))
  · exact hit
  apply False.elim
  apply distinguish t k l kl lt hk
  intro n q len
  have reduce (a : Nat) :
      Live (t+n) (a+2^t*q) ↔ Live (t+n) (a+2^t*(q%2^n)) := by
    have split : a+2^t*q = a+2^t*(q%2^n)+2^(t+n)*(q/2^n) := by
      rw [Nat.pow_add, Nat.mul_assoc (2^t), Nat.add_assoc, ← Nat.mul_add, Nat.mod_add_div]
    rw [split]
    unfold Live ByTime
    constructor
    · rintro h ⟨j, pos, le, good⟩
      exact h ⟨j, pos, le, by rw [counts_lift _ _ _ j le]; exact good⟩
    · rintro h ⟨j, pos, le, good⟩
      rw [counts_lift _ _ _ j le] at good
      exact h ⟨j, pos, le, good⟩
  rw [reduce k, reduce l]
  exact Classical.byContradiction fun ne =>
    hit ⟨n, q%2^n, len, Nat.mod_lt _ (Nat.two_pow_pos _), ne⟩

/-- At level 13n, one block of 7n parameter bits forces 7n+2 odd
inputs. The remaining 6n bits give 2^(6n) pairwise distinct live states. -/
theorem many_states (n : Nat) :
    ∃ f : Nat → Nat,
      (∀ i < 2^(6*n), f i < 2^(13*n) ∧ Live (13*n) (f i)) ∧
      (∀ i j, i < j → j < 2^(6*n) → ¬ Agree (13*n) (f i) (f j) (3*(13*n)+20)) := by
  obtain ⟨k, _, lo, odds⟩ := CollatzTiltedDelay.all_odd_in_block 0 (7*n)
  rw [Nat.zero_add] at lo
  have live : Live (7*n) k := by
    rintro ⟨j, pos, le, bad⟩
    obtain ⟨d, eq⟩ := Nat.exists_eq_add_of_le le
    have split := oddCount_add_steps (seed k) j d
    rw [← eq, odds] at split
    have := oddCount_le (iterate (seed k) j) d
    omega
  let f (i : Nat) := k+2^(7*n)*i
  have good (i : Nat) (hi : i < 2^(6*n)) : f i < 2^(13*n) ∧ Live (13*n) (f i) := by
    rw [show 13*n = 7*n+6*n by omega]
    constructor
    · have bound := Nat.mul_le_mul_left (2^(7*n)) (show i+1 ≤ 2^(6*n) from hi)
      rw [Nat.mul_succ, ← Nat.pow_add] at bound
      dsimp only [f]
      omega
    · exact live_of_slack _ _ _ i live (by omega)
  refine ⟨f, good, ?_⟩
  intro i j ij small
  have order : f i < f j :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left ij (Nat.two_pow_pos _)) _
  exact distinguish _ _ _ order (good j small).1 (good i (Nat.lt_trans ij small)).2

end CollatzAdaptiveMemory
