import SmallMachine13820
import SmallMachine13814Invariant

/-!
# A two-tick shift on 13814

This formalizes the whole-word calculation on the message board
(23 December 2026, 00:06 UTC) and retains the high remainder explicitly.
The argument starts at the low end. It does not license the same
replacement inside a word with other bits below the block.
-/

namespace SmallMachine13814
open SmallMachineSlow
open SmallMachine13820 (ones)
open SmallMachinePump (run_add)

/-- Low end first, a zeros then 10, then the remaining input u. -/
def front (a u : Nat) : Nat := 2^a * (1 + 4*u)

/-- Special case with only ones remaining, as in the original block law. -/
def P (a c : Nat) : Nat := front a (ones c 0)

private theorem readZero (q : State) (x : Nat) :
    scan 13814 q (2*x) =
      out 13814 q 0 + 2 * scan 13814 (next 13814 q 0) x := by
  rw [scan_step flushes, show low (2*x) = 0 from
    Fin.ext (by change (2*x)%2 = 0; omega), show 2*x/2 = x by omega]

private theorem readOne (q : State) (x : Nat) :
    scan 13814 q (1+2*x) =
      out 13814 q 1 + 2 * scan 13814 (next 13814 q 1) x := by
  rw [scan_step flushes, show low (1+2*x) = 1 from
    Fin.ext (by change (1+2*x)%2 = 1; omega), show (1+2*x)/2 = x by omega]

/-- State B copies all the final ones and emits one extra one. -/
private theorem endB (c : Nat) : scan 13814 1 (ones c 0) = ones (c+1) 0 := by
  induction c with
  | zero => decide +kernel
  | succ c ih =>
    rw [ones, readOne, show out 13814 1 1 = 1 by decide,
      show next 13814 1 1 = 1 by decide, ih, ← ones]

private theorem moreZero (a c : Nat) : front (a+1) c = 2 * front a c := by
  rw [front, Nat.pow_succ', Nat.mul_assoc, front]

/-- C copies the initial zeros. The next two bits take C to A to B. -/
theorem scanC_front (a c : Nat) : scan 13814 2 (front a c) = front a (scan 13814 1 c) := by
  induction a with
  | zero =>
    simp only [front, Nat.pow_zero, Nat.one_mul]
    rw [show 4 * c = 2 * (2 * c) by omega, readOne,
      show out 13814 2 1 = 1 by decide, show next 13814 2 1 = 0 by decide,
      readZero, show out 13814 0 0 = 0 by decide, show next 13814 0 0 = 1 by decide]
    omega
  | succ a ih =>
    rw [moreZero, readZero, show out 13814 2 0 = 0 by decide,
      show next 13814 2 0 = 2 by decide, ih, Nat.zero_add, moreZero]

/-- Two low zeros alone put both scans into C. This part holds even
before the orbit enters the invariant. -/
theorem two_zeros (x : Nat) :
    run 13814 (4*x) 2 = scan 13814 2 (scan 13814 2 x) := by
  have first : tick 13814 (4*x) = 1 + 2 * scan 13814 2 x := by
    rw [tick_step flushes, show low (4*x) = 0 from Fin.ext (by change (4*x)%2 = 0; omega),
        show 4*x/2 = 2*x by omega, show next 13814 0 0 = 1 by decide, readZero]
    rfl
  have second (z : Nat) : tick 13814 (1+2*z) = scan 13814 2 z := by
    rw [tick_step flushes,
        show low (1+2*z) = 1 from Fin.ext (by change (1+2*z)%2 = 1; omega),
        show (1+2*z)/2 = z by omega]
    rfl
  change tick 13814 (tick 13814 (4*x)) = _
  rw [first, second]

/-- The part above the marker is processed twice from B. It is not
assumed to be empty, all ones, or unchanged. -/
theorem front_two (a u : Nat) :
    run 13814 (front (a+2) u) 2 = front a (scan 13814 1 (scan 13814 1 u)) := by
  rw [moreZero, moreZero, ← Nat.mul_assoc, show 2*2 = 4 by decide,
      two_zeros, scanC_front, scanC_front]

/-- At any time from two onwards, two or more low zeros force the
marker. The next two ticks remove exactly two of these zeros. -/
theorem orbit_front (x t a u : Nat) (ht : 2 ≤ t) (odd : u%2 = 1)
    (hx : run 13814 x t = 2^(a+2)*u) :
    ∃ w, u = 1 + 4*w ∧ w%2 = 1 ∧
      run 13814 x (t+2) = front a (scan 13814 1 (scan 13814 1 w)) := by
  have h := trailing (enter x t ht) (a+2) u (by omega) odd hx
  refine ⟨u/4, by omega, by omega, ?_⟩
  have e : run 13814 x t = front (a+2) (u/4) := by
    rw [hx, front, show 1 + 4*(u/4) = u by omega]
  rw [run_add, e, front_two]

/-- In conventional binary the odd part must end in 101. After two
ticks the odd part ends in 11101, whatever the higher bits were. -/
theorem orbit_bits (x t a u : Nat) (ht : 2 ≤ t) (odd : u%2 = 1)
    (hx : run 13814 x t = 2^(a+2)*u) :
    u%8 = 5 ∧ ∃ v, run 13814 x (t+2) = 2^a*v ∧ v%32 = 29 := by
  obtain ⟨w, hw, ho, e⟩ := orbit_front x t a u ht odd hx
  refine ⟨by omega, 1 + 4 * scan 13814 1 (scan 13814 1 w), e, ?_⟩
  have b (y : Nat) : scan 13814 1 (1+2*y) = 1 + 2 * scan 13814 1 y := by
    rw [readOne]; rfl
  have last (y : Nat) : scan 13814 1 y % 2 = 1 := (scan_allows 1 y).2.1
  obtain ⟨y, rfl⟩ : ∃ y, w = 1+2*y := ⟨w/2, by omega⟩
  rw [b, b, show scan 13814 1 y = 1 + 2*(scan 13814 1 y/2) by
    have := last y; omega, b]
  have := last (scan 13814 1 y/2)
  omega

theorem block_two (a c : Nat) : run 13814 (P (a+2) c) 2 = P a (c+2) := by
  rw [P, front_two, endB, endB, P]

/-- Repeat the shift while enough initial zeros remain. -/
theorem block_slide (a c k : Nat) :
    run 13814 (P (a+2*k) c) (2*k) = P a (c+2*k) := by
  induction k generalizing c with
  | zero => simp [run]
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm (2*k) 2, run_add,
      block_two, ih, Nat.add_assoc]

end SmallMachine13814
