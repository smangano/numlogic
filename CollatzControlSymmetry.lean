import CollatzControlOrder

/-!
# One Boolean output detects every nontrivial affine action

A Boolean function that flips when its top bit changes has no symmetry
of the form x ↦ 3^s x + b modulo a power of two of at least eight.
Repeated squaring doubles the divisibility of both exponent and offset.
-/
namespace BooleanMachine

theorem periodic_respects_mod {f : Nat → Bool} {m : Nat}
    (per : ∀ x, f (x+m) = f x) {x y : Nat} (e : x % m = y % m) : f x = f y := by
  have many (z k : Nat) : f (z+k*m) = f z := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, per, ih]
  obtain ⟨i,j,eq⟩ := Nat.mod_eq_mod_iff.mp e
  rw [← many x i, eq, many]

private theorem half_dvd (k a b : Nat)
    (e : (a+1)*b % 2^(k+1) = 0) (ha : a % 4 = 1) : 2^k ∣ b := by
  let v := (a+1)/2
  have hv : a+1 = 2*v := by unfold v; omega
  have odd : v%2=1 := by unfold v; omega
  have cop : Nat.Coprime 2 v := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec, odd]
    decide
  apply (cop.pow_left k).dvd_of_dvd_mul_left
  have d := Nat.dvd_of_mod_eq_zero e
  rw [hv, Nat.mul_assoc, Nat.pow_succ', Nat.mul_dvd_mul_iff_left (by decide)] at d
  exact d

/-- Modulo eight, slope 3 is possible for an involution.  An even
intercept then puts at least one point opposite its image. -/
private theorem small_case (a b : Nat) (ha : a % 8 = 3)
    (e : (a+1)*b % 8 = 0) : ∃ x, (a*x+b)%8 = (x+4)%8 := by
  rw [Nat.mul_mod, Nat.add_mod, ha] at e
  change 4 * (b%8) % 8 = 0 at e
  have eb : b%8 = 0 ∨ b%8 = 2 ∨ b%8 = 4 ∨ b%8 = 6 := by omega
  rcases eb with hb|hb|hb|hb
  · exact ⟨2, by rw [Nat.add_mod, Nat.mul_mod, ha, hb]⟩
  · exact ⟨1, by rw [Nat.add_mod, Nat.mul_mod, ha, hb]⟩
  · exact ⟨0, by rw [Nat.add_mod, Nat.mul_mod, ha, hb]⟩
  · exact ⟨3, by rw [Nat.add_mod, Nat.mul_mod, ha, hb]⟩

private theorem one_mod (h : Nat) (hh : 3 ≤ h) (s : Nat) (hs : 2^(h-2) ∣ s) :
    3^s % 2^h = 1 := by
  have e := (three_period h hh s 0).mpr (by rw [Nat.mod_eq_zero_of_dvd hs, Nat.zero_mod])
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega : 1 < 2^h)] at e
  exact e

private theorem half_options {x n r : Nat} (pos : 0 < n) (lo : x % n = r) :
    x % (2*n) = r ∨ x % (2*n) = n + r := by
  have rel : (x % (2*n)) % n = r := by
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left n 2), lo]
  have hi := Nat.mod_lt x (show 0 < 2*n by omega)
  by_cases lt : x % (2*n) < n
  · exact .inl (by rwa [Nat.mod_eq_of_lt lt] at rel)
  · have add : x % (2*n) = n + (x % (2*n) - n) := by omega
    rw [add, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : x % (2*n) - n < n)] at rel
    exact .inr (by omega)

/-- Once the square is trivial, all lower bits are fixed (apart from the
modulo-eight case handled above).  Testing 0 and 1 detects any top-bit change. -/
private theorem involution (h : Nat) (hh : 3 ≤ h) (s b : Nat)
    (free : ∀ x, (3^s*x+b)%2^h ≠ (x+2^(h-1))%2^h)
    (hs : 3^(s+s)%2^h = 1) (hb : (3^s+1)*b%2^h = 0) :
    3^s % 2^h = 1 ∧ b % 2^h = 0 := by
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ h-1 by omega)
  have r : 3^s % 2^(h-1) = 1 := by
    by_cases h3 : h = 3
    · subst h
      rcases (show s % 2 = 0 ∨ s % 2 = 1 by omega) with h0 | h1
      · have k := one_mod 3 (by decide) s (Nat.dvd_of_mod_eq_zero h0)
        rw [← Nat.mod_mod_of_dvd _ (by decide : 2^(3-1) ∣ 2^3), k]
      · have k : 3^s % 8 = 3 := (three_period 3 (by decide) s 1).mpr h1
        obtain ⟨x,e⟩ := small_case _ _ k hb
        exact (free x e).elim
    · have w := Nat.pow_le_pow_right (by decide : 0 < 2) hh
      have d := (three_period h hh (s+s) 0).mp
        (by rw [hs,Nat.pow_zero,Nat.mod_eq_of_lt (by omega : 1 < 2^h)])
      rw [Nat.zero_mod] at d
      have dv := Nat.dvd_of_mod_eq_zero d
      rw [← Nat.two_mul, show h-2 = h-1-2+1 by omega,
        Nat.pow_succ',Nat.mul_dvd_mul_iff_left (by decide)] at dv
      exact one_mod _ (by omega) _ dv
  have m : 3^s % 4 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ (show 4 ∣ 2^(h-1) from
          Nat.pow_dvd_pow 2 (show 2 ≤ h-1 by omega)), r]
  have e := half_dvd (h-1) _ _ (by rwa [show h-1+1=h by omega]) m
  have big : 2^h = 2 * 2^(h-1) := by
    rw [← Nat.pow_succ', show (h-1).succ=h by omega]
  have pos : 0 < 2^(h-1) := by omega
  have nb : b % 2^h = 0 := by
    have bne := free 0
    rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : 2^(h-1)<2^h)] at bne
    have opts := half_options pos (Nat.mod_eq_zero_of_dvd e)
    rw [← big, Nat.add_zero] at opts
    exact opts.resolve_right bne
  have ane := free 1
  rw [Nat.mul_one, Nat.add_mod, nb, Nat.add_zero, Nat.mod_mod,
    Nat.mod_eq_of_lt (by omega : 1+2^(h-1)<2^h), Nat.add_comm] at ane
  have opts := half_options pos r
  rw [← big] at opts
  exact ⟨opts.resolve_right ane, nb⟩

/-- Invariance under one affine operation forces its slope and intercept
to coincide with the identity, even when only a single bit is observed. -/
theorem no_affine_symmetry (h : Nat) (hh : 3 ≤ h) (f : Nat → Bool)
    (per : ∀ x, f (x + 2^h) = f x) (flip : ∀ x, f (x + 2^(h-1)) ≠ f x)
    (s b : Nat) (sym : ∀ x, f (3^s*x+b) = f x) : 3^s % 2^h = 1 ∧ b%2^h = 0 := by
  suffices go : ∀ (n j : Nat), n+j=h → ∀ (s b : Nat), 2^j ∣ s → 2^j ∣ b →
      (∀ x, f (3^s*x+b) = f x) → 3^s % 2^h = 1 ∧ b%2^h = 0 by
    exact go h 0 rfl s b (by simp) (by simp) sym
  intro n
  induction n with
  | zero =>
    intro j e s b ds db _
    rw [show j = h by omega] at ds db
    exact ⟨one_mod _ hh s (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) ds),
      Nat.mod_eq_zero_of_dvd db⟩
  | succ n ih =>
    intro j e s b ds db sym
    have odd : 3^s % 2 = 1 := by rw [Nat.pow_mod]; simp
    have even : 2 ∣ 3^s+1 := by omega
    have ds' : 2^(j+1) ∣ s+s := by
      rw [Nat.pow_succ', ← Nat.two_mul]
      exact Nat.mul_dvd_mul_left 2 ds
    have db' : 2^(j+1) ∣ (3^s+1)*b := by
      rw [Nat.pow_succ']
      exact Nat.mul_dvd_mul even db
    have sym' (x : Nat) : f (3^(s+s) * x + (3^s+1)*b) = f x := by
      rw [Nat.pow_add, Nat.mul_assoc, Nat.add_mul, Nat.one_mul,
        ← Nat.add_assoc, ← Nat.mul_add, sym, sym]
    obtain ⟨a,c⟩ := ih (j+1) (by omega) _ _ ds' db' sym'
    apply involution h hh s b _ a c
    intro x eq
    exact flip x ((periodic_respects_mod per eq).symm.trans (sym x))

end BooleanMachine
