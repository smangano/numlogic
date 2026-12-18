import BooleanCollatz

/-!
# A finite base case for the Boolean circuit

Words run low wire first and continue with false wires. Reflect the same
gates onto lists so Lean's kernel can check the finite tree of inputs.
The circuit may grow a longer word at any tick.
-/

namespace BooleanMachine
namespace Small

private def wires : List Bool → Bits
  | [] => zeros
  | b :: bs => push b (wires bs)

private def scan : Carry → List Bool → List Bool
  | .c0, [] => []
  | .c1, [] => [true]
  | .c2, [] => [false, true]
  | c, b :: bs => emit c b :: scan (next c b) bs

private theorem wires_scan (c : Carry) (bs : List Bool) :
    wires (scan c bs) = mul c (wires bs) := by
  induction bs generalizing c with
  | nil =>
    cases c
    · exact mul_clear.symm
    · exact mul_single.symm
    · exact mul_double.symm
  | cons b bs ih =>
    rw [scan, wires, wires, mul_push, ih]

private def tick : List Bool → List Bool
  | [] => []
  | false :: bs => bs
  | true :: bs => scan .c2 bs

private theorem wires_tick (bs : List Bool) :
    wires (tick bs) = collatz (wires bs) := by
  match bs with
  | [] => rfl
  | false :: _ => rfl
  | true :: bs => exact wires_scan .c2 bs

private def dark : List Bool → Bool
  | [] => true
  | b :: bs => !b && dark bs

private theorem wires_dark {bs : List Bool} (h : dark bs = true) :
    wires bs = zeros := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      rw [wires, ih h]
      exact push_tail zeros
    | true => contradiction

private def atOne : List Bool → Bool
  | true :: bs => dark bs
  | _ => false

private theorem wires_one {bs : List Bool} (h : atOne bs = true) :
    wires bs = one := by
  match bs with
  | true :: bs => rw [wires, wires_dark (bs := bs) h]; rfl
  | false :: _ | [] => contradiction

private def test : Nat → List Bool → Bool
  | 0, bs => atOne bs
  | t+1, bs => atOne bs || test t (tick bs)

private theorem test_sound {t : Nat} {bs : List Bool} (h : test t bs = true) :
    ∃ s, s ≤ t ∧ run collatz (wires bs) s = one := by
  induction t generalizing bs with
  | zero => exact ⟨0, Nat.zero_le _, wires_one h⟩
  | succ t ih =>
    rw [test, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_le _, wires_one h⟩
    · obtain ⟨s, bound, hs⟩ := ih h
      rw [wires_tick] at hs
      exact ⟨s+1, Nat.succ_le_succ bound, hs⟩

/-- Split each unspecified low wire. The high suffix is fixed. -/
private def tree (t : Nat) : Nat → List Bool → Bool
  | 0, bs => dark bs || test t bs
  | n+1, bs => tree t n (false :: bs) && tree t n (true :: bs)

private theorem tree_sound {t n : Nat} {bs : List Bool} (checked : tree t n bs = true)
    {x : Bits} (h : run tail x n = wires bs) (live : Live x) :
    ∃ s, s ≤ t ∧ run collatz x s = one := by
  induction n generalizing bs with
  | zero =>
    change x = wires bs at h
    subst x
    rw [tree, Bool.or_eq_true] at checked
    rcases checked with off | success
    · rw [wires_dark off] at live
      exact (not_live_zeros live).elim
    · exact test_sound success
  | succ n ih =>
    rw [tree, Bool.and_eq_true] at checked
    rw [run_succ_end] at h
    apply ih (bs := run tail x n 0 :: bs)
    · cases run tail x n 0
      · exact checked.left
      · exact checked.right
    · rw [wires, ← h, push_tail]

private theorem checked_eight : tree 81 8 [] = true := by decide +kernel

end Small

/-- Every live input supported on the first eight wires reaches one
within 81 shortcut ticks, with no width restriction on later states. -/
theorem small_hits_within {x : Bits} (h : run tail x 8 = zeros) (live : Live x) :
    ∃ s, s ≤ 81 ∧ run collatz x s = one :=
  Small.tree_sound Small.checked_eight h live

theorem small_hits {x : Bits} (h : run tail x 8 = zeros) (live : Live x) :
    HitsOne x := by
  obtain ⟨s, _, hit⟩ := small_hits_within h live
  exact ⟨s, hit⟩

end BooleanMachine
