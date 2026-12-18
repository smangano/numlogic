import CollatzRecodingCost

/-!
# Existence of the finite-width translators

Choose either orientation of the first bit. One more output bit can
then be reconstructed by lifting the prescribed image of the next
state through the chosen branch of the 5x+1 map.
-/

namespace BooleanMachine

open CollatzDescent

private theorem shift_eq (x d m : Nat) : x % m = (x+d) % m ↔ m ∣ d := by
  constructor
  · intro e
    obtain ⟨i,j,h⟩ := Nat.mod_eq_mod_iff.mp e
    have z : d % m = 0 % m := Nat.mod_eq_mod_iff.mpr ⟨j,i,by omega⟩
    exact Nat.dvd_of_mod_eq_zero (z.trans (Nat.zero_mod m))
  · rintro ⟨k,rfl⟩
    rw [Nat.add_mul_mod_self_left]

/-- On each parity branch the multiplier is invertible modulo powers of two. -/
private theorem one_bit (S a : Nat → Nat) (unit : ∀ x, Nat.Coprime 2 (a x))
    (lift : ∀ x t, S (x+2*t) = S x + a x*t) (x y n : Nat) :
    x % 2^(n+1) = y % 2^(n+1) ↔ x % 2 = y % 2 ∧ S x % 2^n = S y % 2^n := by
  have ordered (u v : Nat) (le : u ≤ v) (par : u % 2 = v % 2) :
      u % 2^(n+1) = v % 2^(n+1) ↔ S u % 2^n = S v % 2^n := by
    obtain ⟨t, rfl⟩ : ∃ t, v = u+2*t := ⟨(v-u)/2,by omega⟩
    rw [lift, shift_eq, shift_eq, Nat.pow_succ',
      Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
    exact ⟨fun d => Nat.dvd_mul_left_of_dvd d _, ((unit u).pow_left n).dvd_of_dvd_mul_left⟩
  by_cases par : x % 2 = y % 2
  · rw [and_iff_right par]
    rcases Nat.le_total x y with le|le
    · exact ordered x y le par
    · have back := ordered y x le par.symm
      exact ⟨fun e => (back.mp e.symm).symm, fun e => (back.mpr e.symm).symm⟩
  · have d : 2 ∣ 2^(n+1) := ⟨2^n,Nat.pow_succ'⟩
    refine ⟨fun e => False.elim (par ?_), fun h => False.elim (par h.1)⟩
    rw [← Nat.mod_mod_of_dvd x d, ← Nat.mod_mod_of_dvd y d, e]

private theorem bit3 (x y n : Nat) :
    x % 2^(n+1) = y % 2^(n+1) ↔ x % 2 = y % 2 ∧ step x % 2^n = step y % 2^n :=
  one_bit step stepScale (by intro x; unfold stepScale; split <;> decide)
    step_add_two_mul x y n

private theorem bit5 (x y n : Nat) :
    x % 2^(n+1) = y % 2^(n+1) ↔ x % 2 = y % 2 ∧ step5 x % 2^n = step5 y % 2^n :=
  one_bit step5 (fun t => if t%2 = 0 then 1 else 5) (by intro x; dsimp only; split <;> decide)
    step5_add x y n

private theorem preimage5 (n b w : Nat) (bit : b < 2) :
    ∃ y, y % 2 = b ∧ step5 y % 2^n = w % 2^n := by
  obtain ⟨t, _, eq⟩ := recoding_onto n (if b%2 = 0 then 1 else 5)
    (by split <;> decide) (step5 b) w
  exact ⟨b+2*t, by omega, by rw [step5_add, eq]⟩

/-- Each orientation admits a translator at every width. -/
theorem recoding_exists (N : Nat) (flip : Bool) :
    ∃ H, Translator N H ∧ ∀ x, H x % 2 = if flip then 1 - x%2 else x%2 := by
  let bit (x : Nat) := if flip then 1 - x%2 else x%2
  have small (x) : bit x < 2 := by unfold bit; split <;> omega
  induction N with
  | zero =>
    refine ⟨bit, ⟨?_, fun n hn => by omega⟩, fun x => Nat.mod_eq_of_lt (small x)⟩
    intro n hn x y
    rw [show n = 0 by omega]
    simp [Nat.mod_one]
  | succ n ih =>
    obtain ⟨G, tr, prev⟩ := ih
    have lift (x : Nat) := preimage5 n (bit x) (G (step x)) (small x)
    let H := fun x => Classical.choose (lift x)
    have low (x) : H x % 2 = bit x := (Classical.choose_spec (lift x)).1
    have clock (x t : Nat) (ht : t ≤ n) : step5 (H x) % 2^t = G (step x) % 2^t := by
      have d := Nat.pow_dvd_pow 2 ht
      rw [← Nat.mod_mod_of_dvd _ d, ← Nat.mod_mod_of_dvd (G (step x)) d]
      exact congrArg (· % 2^t) (Classical.choose_spec (lift x)).2
    refine ⟨H, ⟨?_, ?_⟩, low⟩
    · intro t ht x y
      cases t with
      | zero => simp [Nat.mod_one]
      | succ t =>
        have e : bit x = bit y ↔ x % 2 = y % 2 := by unfold bit; split <;> omega
        rw [bit5, bit3 x y t, low, low, e, clock x t (by omega), clock y t (by omega),
          tr.iso t (by omega)]
    · intro t ht x
      rw [clock x t (by omega)]
      cases t with
      | zero => simp [Nat.mod_one]
      | succ t =>
        rw [bit5, low, prev, clock _ t (by omega), tr.clock t (by omega)]
        exact ⟨rfl, rfl⟩

/-- The orientation of the very first bit fixes every subsequent bit.
Thus the two parity choices exhaust all translators at positive width. -/
theorem recoding_unique {N : Nat} {H G : Nat → Nat}
    (h : Translator N H) (g : Translator N G) (same : H 0 % 2 = G 0 % 2)
    (x : Nat) : H x % 2^N = G x % 2^N := by
  suffices agree : ∀ n, n ≤ N → ∀ y, H y % 2^n = G y % 2^n from agree N (by omega) x
  intro n
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    intro le y
    rw [bit5, ← h.clock _ le, ← g.clock _ le]
    refine ⟨?_, ih (by omega) _⟩
    have e : H y % 2 = H 0 % 2 ↔ G y % 2 = G 0 % 2 :=
      (h.iso 1 (by omega) y 0).trans (g.iso 1 (by omega) y 0).symm
    omega

end BooleanMachine
