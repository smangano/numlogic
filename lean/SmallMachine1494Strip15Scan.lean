import SmallMachine1494Endings

/-!
# Simulating a strip of 1494 from its outgoing letters

A row update reads the stored bits low end first. Processing one row of
a strip this way agrees with feeding the letters through successive
columns. Thus any graph that simulates a single row and tracks the gap
clock covers the complete output of the strip.
-/

namespace SmallMachine1494.Improved
open SmallMachineSlow
open SmallMachineGrowth (feed)
open SmallMachinePump (put low_put finish emit)
open SmallMachine1494Gap (Clock Valid allows advance)
open Endings (strip)

/-- Exit letter and new contents after one pass across d cells.
Only the d low bits of x are used, including any leading zeros. -/
def act : Nat → Nat → State → State × Nat
  | 0, _, q => (q, 0)
  | d+1, x, q =>
    let b := low x
    let p := act d (x / 2) (next 1494 q b)
    (p.1, out 1494 q b + 2 * p.2)

theorem act_put (bs : List Bit) (q : State) :
    act bs.length (put bs 0) q = (finish 1494 q bs, put (emit 1494 q bs) 0) := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih =>
    have div : put (b :: bs) 0 / 2 = put bs 0 := by rw [put]; omega
    rw [List.length_cons, act, low_put, div, ih]
    rfl

private theorem put_lt (bs : List Bit) : put bs 0 < 2^bs.length := by
  induction bs with
  | nil => exact Nat.zero_lt_one
  | cons b bs ih =>
    rw [put, List.length_cons, Nat.pow_succ]
    omega

private theorem emit_length (q : State) (bs : List Bit) :
    (emit 1494 q bs).length = bs.length := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih => rw [emit, List.length_cons, ih, List.length_cons]

/-- Reading the first row updates each stored bit exactly as in emit. -/
theorem strip_cons (q : State) (w : List State) (bs : List Bit) :
    strip (q :: w) bs = finish 1494 q bs :: strip w (emit 1494 q bs) := by
  unfold strip
  induction bs generalizing q w with
  | nil => rfl
  | cons b bs ih =>
    have h : through (q :: w) b =
        next 1494 q b :: through w ⟨out 1494 q b, Nat.mod_lt _ (by decide)⟩ := by
      simp only [through, feed, show low b.val = b from Fin.ext (Nat.mod_eq_of_lt b.isLt)]
    rw [List.foldl_cons, h, ih]
    rfl

theorem valid_strip (w : List State) (bs : List Bit) (h : Valid none w) :
    Valid none (strip w bs) := by
  unfold strip
  induction bs generalizing w with
  | nil => exact h
  | cons b bs ih => exact ih _ (h.feed b.val)

/-- Simulation from an arbitrary node and current cell contents. The
clock condition applies to the outgoing letters only. -/
theorem simulate (d : Nat) (edge : Nat → State → Nat) (mem : Nat → Nat → Prop)
    (clock : Nat → Clock)
    (step : ∀ s x q, mem s x → let p := act d x q
      allows (clock s) p.1 →
        mem (edge s p.1) p.2 ∧ clock (edge s p.1) = advance (clock s) p.1)
    (w : List State) (bs : List Bit) (s : Nat)
    (valid : Valid (clock s) (strip w bs)) (len : bs.length = d)
    (hs : mem s (put bs 0)) :
    ∃ x, mem ((strip w bs).foldl edge s) x := by
  induction w generalizing bs s with
  | nil =>
    rw [List.eq_nil_of_length_eq_zero (Endings.strip_length [] bs)]
    exact ⟨_, hs⟩
  | cons q w ih =>
    rw [strip_cons] at valid ⊢
    rw [Valid] at valid
    rw [List.foldl_cons]
    have h := step s _ q hs
    rw [← len, act_put] at h
    obtain ⟨hm, hc⟩ := h valid.1
    apply ih (emit 1494 q bs) _ _ ((emit_length q bs).trans len) hm
    rw [hc]
    exact valid.2

/-- At fifteen cells the initial node contains every padded word.
Every valid input then gives a path ending at a nonempty node. -/
theorem strip_sim (edge : Nat → State → Nat) (mem : Nat → Nat → Prop)
    (clock : Nat → Clock)
    (init : ∀ x < 32768, mem 1 x) (cinit : clock 1 = none)
    (step : ∀ s x q, mem s x → let p := act 15 x q
      allows (clock s) p.1 →
        mem (edge s p.1) p.2 ∧ clock (edge s p.1) = advance (clock s) p.1)
    (w : List State) (bs : List Bit) (valid : Valid none w) (len : bs.length = 15) :
    ∃ x, mem ((strip w bs).foldl edge 1) x := by
  apply simulate 15 edge mem clock step w bs 1 _ len
  · have h := put_lt bs
    rw [len] at h
    exact init _ h
  · rw [cinit]
    exact valid_strip w bs valid

end SmallMachine1494.Improved
