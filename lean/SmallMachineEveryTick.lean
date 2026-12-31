import SmallMachinePump

/-!
# Starts that widen at every tick

A pump witness whose repeated block is as long as its round (the number of
phases) gains one block, hence exactly that many wires, per round. So the
width after `m` rounds is the starting width plus `m` times the round length.
A three-state tick widens by at most one wire, so each tick of the orbit
widens by exactly one. See `notes/small-machine-payback.md`.
-/

namespace SmallMachineEveryTick
open SmallMachineSlow SmallMachinePump

theorem put_lower (w : Word) {z k : Nat} (h : 2 ^ k ≤ z) : 2 ^ (k + w.length) ≤ put w z := by
  induction w with
  | nil => simpa [put] using h
  | cons b bs ih =>
    have e : 2 ^ (k + (b :: bs).length) = 2 * 2 ^ (k + bs.length) := by
      rw [List.length_cons, ← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]
    rw [e, put]
    omega

theorem put_upper (w : Word) {z k : Nat} (h : z < 2 ^ k) : put w z < 2 ^ (k + w.length) := by
  induction w with
  | nil => simpa [put] using h
  | cons b bs ih =>
    have e : 2 ^ (k + (b :: bs).length) = 2 * 2 ^ (k + bs.length) := by
      rw [List.length_cons, ← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]
    have hb : b.val < 2 := b.isLt
    rw [e, put]
    omega

theorem copies_lower (w : Word) (m : Nat) {z k : Nat} (h : 2 ^ k ≤ z) :
    2 ^ (k + m * w.length) ≤ copies w m z := by
  induction m with
  | zero => simpa [copies] using h
  | succ m ih =>
    rw [copies, Nat.succ_mul, ← Nat.add_assoc]
    exact put_lower w ih

theorem copies_upper (w : Word) (m : Nat) {z k : Nat} (h : z < 2 ^ k) :
    copies w m z < 2 ^ (k + m * w.length) := by
  induction m with
  | zero => simpa [copies] using h
  | succ m ih =>
    rw [copies, Nat.succ_mul, ← Nat.add_assoc]
    exact put_upper w ih

/-- The width of the start, minus one. -/
def base (p : Phase) : Nat := Nat.log2 (put p.high 0) + (p.rest.length + 1)

/-- A valid pump whose block is as long as its round. -/
def Good (c : Nat) (p : Phase) (rs : List Phase) : Bool :=
  valid c p rs && (p.block.length == rs.length + 1)

theorem widens {c : Nat} {p : Phase} {rs : List Phase} (h : Good c p rs = true) (m : Nat) :
    2 ^ (base p + m * (rs.length + 1)) ≤ run c (p.atCount 0) (m * (rs.length + 1)) ∧
    run c (p.atCount 0) (m * (rs.length + 1)) < 2 ^ (base p + m * (rs.length + 1) + 1) := by
  simp only [Good, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hv, hlen⟩ := h
  have hv' := hv
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hv'
  obtain ⟨⟨⟨hf, _⟩, hz⟩, hc⟩ := hv'
  have many (m : Nat) : run c (p.atCount 0) (m * (rs.length + 1)) = p.atCount m := by
    induction m with
    | zero => simp [run]
    | succ m ih => rw [Nat.succ_mul, run_add, ih, chain_sound hf p p rs hc]
  rw [many, Phase.atCount, ← hlen]
  have lo : 2 ^ Nat.log2 (put p.high 0) ≤ put p.high 0 := Nat.log2_self_le (by omega)
  have hi : put p.high 0 < 2 ^ (Nat.log2 (put p.high 0) + 1) := Nat.lt_log2_self
  have l1 := put_lower (p.first :: p.rest) (copies_lower p.block m lo)
  have u1 := put_upper (p.first :: p.rest) (copies_upper p.block m hi)
  simp only [List.length_cons] at l1 u1
  have e1 : Nat.log2 (put p.high 0) + m * p.block.length + (p.rest.length + 1) =
      base p + m * p.block.length := by unfold base; omega
  have e2 : Nat.log2 (put p.high 0) + 1 + m * p.block.length + (p.rest.length + 1) =
      base p + m * p.block.length + 1 := by unfold base; omega
  rw [e1] at l1
  rw [e2] at u1
  exact ⟨l1, u1⟩

end SmallMachineEveryTick
