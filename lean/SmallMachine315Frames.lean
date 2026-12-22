import SmallMachine315Words

/-!
# The twelve frames of 315 absorption

In high-first base four each row is U V^h C. Read C and then V from the
low end. The scanner returns to the same state on every copy of V.
Both the input and its image therefore satisfy the same second-order
recurrence in h, with the first two values determining the whole sequence.
The finite checks below only concern the twelve transitions and the two
values per transition.
-/

namespace SmallMachine315
open SmallMachineSlow SmallMachinePump

namespace Frames

/-- A function affine in 64^h satisfies this recurrence. -/
private def Rec64 (f : Nat → Nat) : Prop :=
  ∀ h, f (h+1) + 64 * f 0 = 64 * f h + f 1

private theorem rec_unique {f g : Nat → Nat} (hf : Rec64 f) (hg : Rec64 g)
    (e0 : f 0 = g 0) (e1 : f 1 = g 1) (h : Nat) : f h = g h := by
  induction h with
  | zero => exact e0
  | succ h ih =>
    have e := hf h
    rw [ih, e0, e1] at e
    have := hg h
    omega

private theorem shift (v : Word) (x y : Nat) :
    put v x + 2^v.length * y = 2^v.length * x + put v y := by
  induction v with
  | nil => simp [put]
  | cons b bs ih =>
    simp only [put, List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
    omega

/-- Prepending a fixed low word preserves the recurrence. -/
private theorem fixed_low {f : Nat → Nat} (hf : Rec64 f) (u : Word) :
    Rec64 (fun h => put u (f h)) := by
  induction u with
  | nil => exact hf
  | cons b bs ih =>
    intro h
    simp only [put]
    have e := ih h
    dsimp only at e
    omega

private theorem row_rec (u v : Word) (a : Nat) (len : v.length = 6) :
    Rec64 (fun h => put u (copies v h a)) := by
  apply fixed_low (f := fun h => copies v h a)
  intro h
  change put v (copies v h a) + 64*a = 64*copies v h a + put v a
  have e := shift v (copies v h a) a
  rw [len] at e
  exact e

private theorem emit_len (q : State) (v : Word) :
    (emit 315 q v).length = v.length := by
  induction v generalizing q with
  | nil => rfl
  | cons b bs ih => simp [emit, ih]

private theorem image (p : Phase)
    (loop : finish 315 (p.middle 315) p.block = p.middle 315) (h : Nat) :
    tick 315 (p.atCount h) = put (emit 315 (p.entry 315) p.rest)
      (copies (emit 315 (p.middle 315) p.block) h (p.top 315)) := by
  have hf : Flushes 315 := by decide +kernel
  rw [tick_step hf, Phase.atCount, low_put]
  have div (z : Nat) : put (p.first :: p.rest) z / 2 = put p.rest z := by rw [put]; omega
  rw [div, scan_put hf]
  change put (emit 315 (p.entry 315) p.rest)
    (scan 315 (p.middle 315) (copies p.block h (put p.high 0))) = _
  rw [scan_copies hf loop, scan_put hf, scan_zero]
  rfl

private theorem input_rec (p : Phase) (len : p.block.length = 6) : Rec64 p.atCount :=
  row_rec _ _ _ len

private theorem image_rec (p : Phase) (len : p.block.length = 6)
    (loop : finish 315 (p.middle 315) p.block = p.middle 315) :
    Rec64 (fun h => tick 315 (p.atCount h)) := by
  have e := row_rec (emit 315 (p.entry 315) p.rest) (emit 315 (p.middle 315) p.block)
    (p.top 315) ((emit_len _ _).trans len)
  intro h
  simp only [image p loop]
  exact e h

/-- High-first base-four notation for the table, converted to low-first bits. -/
private def bits (ds : List (Fin 4)) : Word :=
  ds.reverse.flatMap fun d =>
    [⟨d.val % 2, Nat.mod_lt _ (by decide)⟩, ⟨d.val / 2, by omega⟩]

private def make (u v c : List (Fin 4)) : Phase :=
  ⟨(bits c).headD 0, (bits c).tail, bits v, bits u⟩

private def rowAt : Nat → Phase
  | 0 => make [2,1] [2,0,1] [2,0,1,2]
  | 1 => make [3] [2,1,0] [2,1,0,2,1]
  | 2 => make [2,1] [1,2,3] [1,2,3,2]
  | 3 => make [3] [2,0,1] [2,0,1,2,1]
  | 4 => make [2,1,0] [2,1,0] [2,1,2]
  | 5 => make [3] [1,2,3] [1,2,3,2,1]
  | 6 => make [2,0] [1,2,0] [1,2,1,2]
  | 7 => make [3,0] [2,1,0] [2,1,2,1]
  | 8 => make [1,0,2,3] [1,2,3] [2,1,2]
  | 9 => make [1,2,3] [2,0,1] [2,1,2,1]
  | 10 => make [2,1] [2,1,0] [2,1,2,1,2]
  | 11 => make [3,2,1] [1,2,3] [2,1,2,1]
  | _ => make [2,1] [2,0,1] [2,1,2,1,2]

set_option maxHeartbeats 0 in
private theorem checked : ∀ i : Fin 12,
    let p := rowAt i.val
    let q := rowAt (i.val+1)
    p.block.length = 6 ∧ q.block.length = 6 ∧
      finish 315 (p.middle 315) p.block = p.middle 315 ∧
      tick 315 (p.atCount 0) = q.atCount 0 ∧
      tick 315 (p.atCount 1) = q.atCount 1 := by
  decide +kernel

private theorem change_row (t h : Nat) (ht : t < 12) :
    tick 315 ((rowAt t).atCount h) = (rowAt (t+1)).atCount h := by
  obtain ⟨l₁,l₂,loop,a,b⟩ := checked ⟨t, ht⟩
  exact rec_unique (image_rec _ l₁ loop) (input_rec _ l₂) a b h

private theorem start (h : Nat) : core (h+1) = (rowAt 0).atCount h := by
  have r : Rec64 (fun k => core (k+1)) := by
    intro k
    change core (k+1+1) + 64 * core 1 = 64 * core (k+1) + core 2
    rw [core.eq_2 (k+1), core.eq_2 1, Nat.add_assoc, Nat.add_comm 6]
  exact rec_unique r (input_rec _ (by decide +kernel)) (by decide +kernel) (by decide +kernel) h

private theorem stop (h : Nat) : (rowAt 12).atCount h = suffix 4 (core h) := by
  have r : Rec64 (fun k => suffix 4 (core k)) := by
    intro k
    dsimp only
    have even : core k % 2 = 0 := by cases k <;> rw [core] <;> omega
    simp only [suffix, core]
    omega
  exact rec_unique (input_rec _ (by decide +kernel)) r (by decide +kernel) (by decide +kernel) h

private theorem reached (h t : Nat) (ht : t ≤ 12) :
    run 315 (core (h+1)) t = (rowAt t).atCount h := by
  induction t with
  | zero => exact start h
  | succ t ih =>
    rw [run, ih (by omega), change_row _ _ ht]

private theorem first_bits : ∀ i : Fin 13, (rowAt i.val).first.val = i.val % 2 := by
  decide +kernel

/-- A fixed low word increases bit length by exactly its length. -/
private theorem put_bounds {a b z : Nat} (u : Word) (hz : 2^a ≤ z ∧ z < 2^b) :
    2^(a+u.length) ≤ put u z ∧ put u z < 2^(b+u.length) := by
  induction u with
  | nil => exact hz
  | cons bit bs ih =>
    simp only [put, List.length_cons, ← Nat.add_assoc, Nat.pow_succ]
    omega

private theorem copies_bounds {a b z : Nat} (v : Word) (len : v.length = 6)
    (h : Nat) (hz : 2^a ≤ z ∧ z < 2^b) :
    2^(a+6*h) ≤ copies v h z ∧ copies v h z < 2^(b+6*h) := by
  induction h with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero, copies] using hz
  | succ h ih =>
    simpa only [copies, Nat.mul_succ, len, ← Nat.add_assoc] using put_bounds v ih

/-- The leading word need not use both bits of its top digit. Measure
that word separately from the repeated triples and the low word. -/
private theorem checked_width : ∀ i : Fin 13,
    let p := rowAt i.val
    let k := (p.first :: p.rest).length
    let w := 12 + (if 8 ≤ i.val then 1 else 0) + (if 10 ≤ i.val then 1 else 0)
    p.block.length = 6 ∧ k < w ∧
      2^(w-1-k) ≤ put p.high 0 ∧ put p.high 0 < 2^(w-k) := by
  decide +kernel

end Frames
open Frames

/-- One triple disappears and four alternating digits appear in twelve ticks. -/
theorem frames_twelve (h : Nat) :
    run 315 (core (h+1)) 12 = suffix 4 (core h) := by
  rw [reached h 12 (by decide), stop]

/-- Each frame changes parity. This is the condition for carrying an
alternating base-four suffix through the twelve transitions. -/
theorem frames_parity (h t : Nat) (ht : t ≤ 12) :
    run 315 (core (h+1)) t % 2 = t % 2 := by
  rw [reached h t ht, Phase.atCount]
  change (low _).val = _
  rw [low_put]
  exact first_bits ⟨t, by omega⟩

/-- The width increases by one bit at tick 8 and again at tick 10. -/
theorem frames_bounds (h t : Nat) (ht : t ≤ 12) :
    let w := 12 + 6*h + (if 8 ≤ t then 1 else 0) + (if 10 ≤ t then 1 else 0)
    2^(w-1) ≤ run 315 (core (h+1)) t ∧ run 315 (core (h+1)) t < 2^w := by
  let p := rowAt t
  let k := (p.first :: p.rest).length
  let base := 12 + (if 8 ≤ t then 1 else 0) + (if 10 ≤ t then 1 else 0)
  intro w
  have check : p.block.length = 6 ∧ k < base ∧
      2^(base-1-k) ≤ put p.high 0 ∧ put p.high 0 < 2^(base-k) :=
    checked_width ⟨t, by omega⟩
  obtain ⟨len, small, high⟩ := check
  have e := put_bounds (p.first :: p.rest) (copies_bounds p.block len h high)
  rw [reached h t ht, show w-1 = base-1-k+6*h+k by omega,
      show w = base-k+6*h+k by omega]
  exact e

end SmallMachine315
