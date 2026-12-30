import OELRoutes
import SmallMachineParents

/-!
# Moving a pair of first entrances along the zero prefixes

D2.10 uses the raw scan A, here taken from state 2 of 14031. Two ticks
on 4x give A(A(x)), with a positive odd value in between. Inverting A
twice lets us prepend two zeros at the cost of two positive ticks.
The same inverse works at both ends of any fixed gap because it commutes
with doubling.
-/

namespace OELRouteLift
open SmallMachineSlow OELRoutes

private theorem decodes : SmallMachineParents.Decodes 14031 :=
  SmallMachineParents.decodes (Or.inr (Or.inl rfl))

/-- Inverse of the unshifted scan, including its finite zero tail. -/
def inverse (x : Nat) := SmallMachineParents.decode 14031 2 x

theorem scan_inverse (x : Nat) : scan 14031 2 (inverse x) = x :=
  decodes.scan_decode 2 x

private theorem inverse_pos {x : Nat} (hx : 0 < x) : 0 < inverse x := by
  apply Nat.pos_of_ne_zero
  intro e
  have h := scan_inverse x
  rw [e, scan_zero, show flush 14031 2 = 0 by decide] at h
  omega

private theorem low_double (x : Nat) : low (2*x) = 0 := by
  apply Fin.ext
  change 2*x%2 = 0
  omega

theorem scan_double (x : Nat) : scan 14031 2 (2*x) = 2 * scan 14031 2 x := by
  rw [scan_step decodes.1, low_double, show 2*x/2 = x by omega]
  rw [show out 14031 2 0 = 0 by decide, Nat.zero_add]
  rfl

theorem inverse_double (x : Nat) : inverse (2*x) = 2 * inverse x := by
  apply decodes.injective 2
  rw [scan_inverse, scan_double, scan_inverse]

theorem tick_four (x : Nat) : tick 14031 (4*x) = 1 + 2 * scan 14031 2 x := by
  have lo : low (4*x) = 0 := by rw [show 4*x = 2*(2*x) by omega, low_double]
  rw [tick_step decodes.1, lo, show 4*x/2 = 2*x by omega,
    scan_step decodes.1, low_double, show 2*x/2 = x by omega]
  rfl

theorem tick_odd (x : Nat) : tick 14031 (1 + 2*x) = scan 14031 2 x := by
  have lo : low (1 + 2*x) = 1 := by
    apply Fin.ext
    change (1 + 2*x)%2 = 1
    omega
  rw [tick_step decodes.1, lo, show (1 + 2*x)/2 = x by omega]
  rfl

private theorem prepend {x y t e : Nat} (a : Via y t e) (hx : 0 < x)
    (step : tick 14031 x = y) : Via x (t+1) e := by
  have shift (i : Nat) : run 14031 x (i+1) = run 14031 y i := by
    rw [Nat.add_comm, SmallMachinePump.run_add, show run 14031 x 1 = y from step]
  refine ⟨by omega, (shift t).trans a.2.1, ?_, ?_⟩
  · have := a.1
    rw [show t+1-1 = (t-1)+1 by omega, shift]
    exact a.2.2.1
  · rintro (_|i) hi
    · exact hx
    rw [shift]
    exact a.2.2.2 i (by omega)

/-- Both new inputs are positive, so no earlier zero is introduced. -/
private theorem prepend_two {x t e : Nat} (a : Via x t e) :
    Via (4 * inverse (inverse x)) (t+2) e := by
  have hx : 0 < x := a.2.2.2 0 a.1
  have odd : Via (1 + 2 * inverse x) (t+1) e :=
    prepend a (by omega) ((tick_odd _).trans (scan_inverse x))
  apply prepend odd (Nat.mul_pos (by decide) (inverse_pos (inverse_pos hx)))
  rw [tick_four, scan_inverse]

/-- Apply the inverse raw scan m times to h. -/
def backwards (h : Nat) : Nat → Nat
  | 0 => h
  | m+1 => inverse (backwards h m)

theorem backwards_scale (h d m : Nat) : backwards (2^d*h) m = 2^d * backwards h m := by
  have scale (x : Nat) : inverse (2^d*x) = 2^d * inverse x := by
    induction d with
    | zero => simp
    | succ d ih => rw [Nat.pow_succ', Nat.mul_assoc, inverse_double, ih, Nat.mul_assoc]
  induction m with
  | zero => rfl
  | succ m ih => rw [backwards, ih, scale, backwards]

/-- Each inverse pair increases the first hitting time by exactly two. -/
theorem delay {h t e : Nat} (a : Via h t e) (m : Nat) (even : m%2 = 0) :
    Via (2^m * backwards h m) (t+m) e := by
  obtain ⟨j,rfl⟩ : ∃ j, m = 2*j := ⟨m/2, by omega⟩
  induction j with
  | zero => simpa [backwards] using a
  | succ j ih =>
    have extended := prepend_two (ih (by omega))
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2^(2*j)), Nat.mul_assoc, ← Nat.add_assoc]
    have shift : 2^(2*j) * backwards h (2*j+2) =
        inverse (inverse (2^(2*j) * backwards h (2*j))) := by
      rw [← backwards_scale, ← backwards_scale, backwards, backwards]
    rw [shift]
    exact extended

/-- Round the length k up to an even m. The high word supplies the one
remaining zero bit exactly when k is odd. -/
def ending (h k : Nat) := 2^(k%2) * backwards h (k+k%2)

theorem lift_explicit {h d t e : Nat} (a : Via (2^d*h) t e) (k : Nat) :
    Via (2^(k+d) * ending h k) (t+(k+k%2)) e := by
  have delayed := delay a (k+k%2) (by omega)
  rw [backwards_scale, Nat.pow_add, Nat.mul_assoc] at delayed
  rw [ending, Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm (2^d)]
  exact delayed

/-- Two low zero prefixes with gap d acquire the same high word. Both
first hitting times increase by the same even delay, with exits unchanged. -/
theorem lift {h d t e u f : Nat} (a : Via h t e) (b : Via (2^d*h) u f) (k : Nat) :
    ∃ H, 0 < H ∧ Via (2^k*H) (t+(k+k%2)) e ∧ Via (2^(k+d)*H) (u+(k+k%2)) f := by
  have base : Via (2^0*h) t e := by simpa using a
  have left := lift_explicit base k
  refine ⟨ending h k, ?_, left, lift_explicit b k⟩
  have pos : 0 < 2^k * ending h k := left.2.2.2 0 left.1
  exact Nat.pos_of_mul_pos_left pos

end OELRouteLift
