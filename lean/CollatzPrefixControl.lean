import CollatzControlInverse
import CollatzControlOrder
import CollatzDigitEnvelope

/-!
# What can a single low word do to every possible continuation?

The low word p has k bits, possibly with zeros at either end. It is
fixed before the high word z is chosen. The deadline for reading an
h-bit result is exactly k shortcut ticks. See notes/prefix-control.md.
-/

namespace BooleanMachine

open CollatzDescent CollatzRunDescent CollatzDigitEnvelope

/-- One and the same prefix realizes the specified action on all high inputs. -/
def Controls (h k t b : Nat) : Prop :=
  ∃ p < 2^k, ∀ z : Nat, iterate (p + 2^k*z) k % 2^h = (b + 3^t*z) % 2^h

private theorem add_cancel_mod {x y a n : Nat}
    (h : (x + a) % n = (y + a) % n) : x % n = y % n := by
  obtain ⟨i,j,eq⟩ := Nat.mod_eq_mod_iff.mp h
  exact Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩

private theorem two_unit (a : Nat) : 2^a % 3 ≠ 0 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    omega

/-- Find B in the first two positive copies of the desired residue.
It must allow the inverse construction before the final r odd ticks. -/
private theorem choose_B (h r b : Nat) (hh : 3 ≤ h) (hr : r < 2^(h-2)) :
    ∃ B, 0 < B ∧ B ≤ 2*2^h ∧ (2^r*B-1)%3 ≠ 0 ∧
      (3^r*B-1)%2^h = b%2^h := by
  let H := 2^h
  let P := 2^(h-2)
  have hH : 0 < H := Nat.pow_pos (by decide)
  have hr' : r ≤ P := Nat.le_of_lt hr
  have order : 3^P % H = 1 % H := by
    change 3^P % 2^h = 3^0 % 2^h
    apply (three_period h hh P 0).mpr
    simp [P]
  let a := (3^(P-r) * (b+1)) % H
  have eq : (3^r*a) % H = (b+1) % H := by
    unfold a
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hr',
        Nat.mul_mod, order, ← Nat.mul_mod, Nat.one_mul]
  obtain ⟨u,hu,le,eq'⟩ : ∃ u, 0 < u ∧ u ≤ H ∧ (3^r*u)%H = (b+1)%H := by
    by_cases zero : a = 0
    · exact ⟨H,hH,Nat.le_refl _,by simpa [zero] using eq⟩
    · exact ⟨a,by omega,Nat.le_of_lt (Nat.mod_lt _ hH),eq⟩
  have sub (v : Nat) (pos : 0 < v) (e : (3^r*v)%H = (b+1)%H) :
      (3^r*v-1)%H = b%H := by
    have := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3) (n := r)) pos
    apply add_cancel_mod (a := 1)
    rw [Nat.sub_add_cancel (by omega)]
    exact e
  by_cases good : (2^r*u-1)%3 ≠ 0
  · exact ⟨u,hu,by omega,good,sub u hu eq'⟩
  · refine ⟨u+H,by omega,by omega,?_,sub _ (by omega) ?_⟩
    · have prod := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) (n := r)) hu
      rw [Nat.mul_add, show 2^r*H = 2^(r+h) by rw [Nat.pow_add]]
      rw [Nat.sub_add_comm (show 1 ≤ 2^r*u from prod),
        Nat.add_mod, show (2^r*u-1)%3 = 0 by omega, Nat.zero_add, Nat.mod_mod]
      exact two_unit (r+h)
    · rw [Nat.mul_add, Nat.add_mul_mod_self_right]
      exact eq'

/-- Offset synthesis. The extra r ticks allow any prescribed exponent
in the interval [m, m + 2^(h-2)). Only m ticks need inverse blocks. -/
private theorem synthesize (h m r b : Nat) (hh : 3 ≤ h) (room : 2*2^h ≤ 3^m)
    (hr : r < 2^(h-2)) :
    ∃ k p, k ≤ 4*m+r ∧ p < 2^k ∧ oddCount p k = m+r ∧
      iterate p k % 2^h = b % 2^h := by
  obtain ⟨B,pos,le,unit,eq⟩ := choose_B h r b hh hr
  have target : 0 < 2^r*B-1 := by omega
  obtain ⟨n,p,cost,size,cnt,hit⟩ := control_inverse m _ target unit
  refine ⟨n+r, p, by omega, ?_, ?_, ?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a := 3^m)
    calc
      p * 3^m ≤ 2^n * (2^r*B-1) := size
      _ < 2^n * (2^r*3^m) := by
        have := Nat.mul_le_mul_left (2^r) (Nat.le_trans le room)
        exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
      _ = 2^(n+r)*3^m := by rw [Nat.pow_add, Nat.mul_assoc]
  · rw [oddCount_add_steps, hit, cnt, oddCount_two_pow_mul_sub_one B r pos]
  · rw [iterate_add_steps, hit, iterate_two_pow_mul_sub_one B r pos, eq]

/-- A *common* length suffices, even if t is arbitrarily large. -/
theorem control_upper (h m K : Nat) (hh : 3 ≤ h) (room : 2*2^h ≤ 3^m)
    (budget : 4*m + 2^(h-2) ≤ K+1) (t b : Nat) : Controls h K t b := by
  let P := 2^(h-2)
  have hp : 0 < P := Nat.pow_pos (by decide)
  let r := (t+P-m%P)%P
  have hr : r < P := Nat.mod_lt _ hp
  have slope : 3^(m+r)%2^h = 3^t%2^h := by
    apply (three_period h hh _ _).mpr
    change (m+(t+P-m%P)%P)%P = t%P
    have lt := Nat.mod_lt m hp
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod, Nat.add_sub_of_le (by omega),
      Nat.add_mod_right]
  obtain ⟨n,p,cost,size,cnt,hit⟩ := synthesize h m r b hh room hr
  have le : n ≤ K := by unfold P at hr; omega
  let e := K-n
  have split : K = e+n := by unfold e; omega
  refine ⟨2^e*p, ?_, ?_⟩
  · rw [split, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left size (Nat.pow_pos (by decide))
  intro z
  have pad : 2^e*p + 2^K*z = 2^e*(p+2^n*z) := by
    rw [split, Nat.pow_add, Nat.mul_add, Nat.mul_assoc]
  rw [pad, split, iterate_add_steps, iterate_two_pow_mul, iterate_add_pow_mul, cnt,
    Nat.add_mod, hit, Nat.mul_mod, slope, ← Nat.mul_mod, ← Nat.add_mod]

/-- Conversely, with 3^t < 2^h, slope 3^t and the greatest offset
cannot fit the t-odd-tick envelope. A full extra period is necessary. -/
theorem control_lower (h k t : Nat) (hh : 3 ≤ h) (small : 3^t < 2^h)
    (hit : Controls h k t (2^h-1)) : t + 2^(h-2) ≤ k := by
  obtain ⟨p,fit,allz⟩ := hit
  have zero := allz 0
  have one := allz 1
  rw [iterate_add_pow_mul, Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero] at zero
  rw [iterate_add_pow_mul, Nat.mul_one, Nat.mul_one, ← Nat.mod_add_mod, zero,
    Nat.mod_add_mod, Nat.add_comm, Nat.add_comm (2^h-1)] at one
  have eq := (three_period h hh _ _).mp (add_cancel_mod one)
  have bound := digit_envelope p k fit
  have pos : 0 < 2^h := Nat.pow_pos (by decide)
  rw [Nat.mod_eq_of_lt (show 2^h-1 < 2^h by omega)] at zero
  have lt : t < oddCount p k := by
    apply Classical.byContradiction
    intro ge
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_of_not_lt ge)
    have weak := Nat.mod_le (iterate p k) (2^h)
    omega
  let P := 2^(h-2)
  have hp : 0 < P := Nat.pow_pos (by decide)
  have dz : (oddCount p k - t) % P = 0 := by
    have diff : ((oddCount p k - t) + t)%P = (0+t)%P := by
      rw [Nat.sub_add_cancel (Nat.le_of_lt lt), Nat.zero_add]
      exact eq
    exact (add_cancel_mod diff).trans (Nat.zero_mod P)
  have lb := Nat.le_of_dvd (show 0 < oddCount p k - t by omega)
    (Nat.dvd_of_mod_eq_zero dz)
  have := oddCount_le p k
  unfold P at lb
  omega

end BooleanMachine
