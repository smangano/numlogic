import SmallMachine13814Image

/-!
# A replacement invariant for 13814

All bit patterns in this file are printed high bit first. Scanning still
starts at the low bit. Every one-tick image avoids 1100. A raw six-bit
window producing 001000 requires 1100 in its input, regardless of the
state at the start of the window. Thus the second tick gives a stronger
invariant. We prove necessity without assuming or asserting sufficiency.
-/

namespace SmallMachine13814
open SmallMachineSlow
open SmallMachinePump (run_add)

/-- Higher input bits cannot affect earlier emissions. Specialization
of the low-bit argument used in SmallMachineFactors.scan_mod. -/
theorem scan_truncate (n : Nat) (q : State) (x : Nat) :
    scan 13814 q x % 2^n = scan 13814 q (x % 2^n) % 2^n := by
  induction n generalizing q x with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Nat.pow_succ']
    have bit : low (x % (2 * 2^n)) = low x :=
      Fin.ext (Nat.mod_mul_right_mod x 2 (2^n))
    have split (b z : Nat) (hb : b < 2) :
        (b + 2*z) % (2*2^n) = b + 2*(z % 2^n) := by
      rw [Nat.mod_mul, show (b+2*z)%2 = b by omega, show (b+2*z)/2 = z by omega]
    have small : out 13814 q (low x) < 2 := Nat.mod_lt _ (by decide)
    rw [scan_step flushes q x, scan_step flushes q (x % (2*2^n)), bit,
        Nat.mod_mul_right_div_self, split _ _ small, split _ _ small, ih]

/-- The only ways to write 001000 are A on 011001 and C on 011000. -/
theorem window_six (q : State) (x : Nat) :
    scan 13814 q x % 64 = 8 ↔ (q = 0 ∧ x%64 = 25) ∨ (q = 2 ∧ x%64 = 24) := by
  have cases64 : ∀ r : State, ∀ u : Fin 64,
      scan 13814 r u.val % 64 = 8 ↔
      (r = 0 ∧ u.val = 25) ∨ (r = 2 ∧ u.val = 24) := by decide +kernel
  exact (congrArg (· = 8) (scan_truncate 6 q x)).to_iff.trans
    (cases64 q ⟨x%64, Nat.mod_lt _ (by decide)⟩)

/-- Drop j low wires. The state at the cut absorbs all the context below it. -/
theorem cut (q : State) (x j : Nat) :
    ∃ s, scan 13814 q x / 2^j = scan 13814 s (x / 2^j) := by
  induction j generalizing q x with
  | zero => exact ⟨q, by simp⟩
  | succ j ih =>
    have small : out 13814 q (low x) < 2 := Nat.mod_lt _ (by decide)
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul x,
        scan_step flushes, show (out 13814 q (low x) +
          2 * scan 13814 (next 13814 q (low x)) (x/2))/2 =
          scan 13814 (next 13814 q (low x)) (x/2) by omega]
    exact ih _ _

/-- This part survives a scan from *any* starting state. -/
def TailOK (x : Nat) : Prop := Avoid 16 12 x ∧ Avoid 64 8 x

theorem tail_scan (q : State) {x : Nat} (hx : Avoid 16 12 x) :
    TailOK (scan 13814 q x) := by
  refine ⟨(scan_allows q x).1, ?_⟩
  intro j bad
  obtain ⟨s,hs⟩ := cut q x j
  rw [hs, window_six] at bad
  have ex := hx (j+1)
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at ex
  omega

theorem tail_closed (q : State) {x : Nat} (hx : TailOK x) :
    TailOK (scan 13814 q x) := tail_scan q hx.1

theorem tail_drop {x : Nat} (h : TailOK x) : TailOK (x/2) :=
  ⟨((avoid_step _ _ _).mp h.1).2, ((avoid_step _ _ _).mp h.2).2⟩

/-- Both forbidden factors are tested after restoring the discarded bit.
This bit is always zero on 13814, even on the zero input. -/
def Invariant (x : Nat) : Prop := TailOK (2*x)

theorem invariant_iff (x : Nat) :
    Invariant x ↔ Image x ∧ Avoid 64 8 x ∧ x%32 ≠ 4 := by
  unfold Invariant TailOK Image
  rw [avoid_step 16 12 (2*x), avoid_step 64 8 (2*x), show 2*x/2 = x by omega]
  have a : (2*x%16 ≠ 12) ↔ (x%8 ≠ 6) := by omega
  have b : (2*x%64 ≠ 8) ↔ (x%32 ≠ 4) := by omega
  rw [a,b]
  exact ⟨fun ⟨⟨p,q⟩,r,s⟩ => ⟨⟨q,p⟩,s,r⟩, fun ⟨⟨q,p⟩,s,r⟩ => ⟨⟨p,q⟩,r,s⟩⟩

theorem restore (x : Nat) : 2 * tick 13814 x = scan 13814 0 x := by
  have zero : ∀ b, out 13814 0 b = 0 := by decide
  rw [tick_step flushes, scan_step flushes 0 x, zero, Nat.zero_add]

theorem image_to_invariant {x : Nat} (h : Image x) : Invariant (tick 13814 x) := by
  rw [Invariant, restore]
  exact tail_scan 0 h.1

theorem closed {x : Nat} (h : Invariant x) : Invariant (tick 13814 x) :=
  image_to_invariant ((invariant_iff x).mp h).1

theorem enter (x t : Nat) (ht : 2 ≤ t) : Invariant (run 13814 x t) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => exact image_to_invariant (image_tick x)
  | succ k ih => exact closed ih

/-- Two is the least uniform deadline. 49 maps to 8, so even restricting
to the exact one-step image does not already force this invariant. -/
theorem sharp : tick 13814 49 = 8 ∧ Image 8 ∧ ¬ Invariant 8 := by
  have h : tick 13814 49 = 8 := by decide +kernel
  exact ⟨h, h ▸ image_tick 49, fun bad => bad.2 1 (by decide)⟩

/-- Restoring the discarded bit really adds a restriction. -/
theorem edge_strict : tick 13814 25 = 4 ∧ Image 4 ∧ TailOK 4 ∧ ¬ Invariant 4 := by
  have h : tick 13814 25 = 4 := by decide +kernel
  have one : Image 4 := h ▸ image_tick 25
  refine ⟨h, one, ⟨one.1, fun i => ?_⟩, fun bad => bad.2 0 (by decide)⟩
  exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_le_of_lt
    (Nat.div_le_self 4 _) (by decide)))

theorem periodic {x n : Nat} (hn : 0 < n) (h : run 13814 x n = x) :
    Invariant x := by
  have ok := enter x (n+n) (by omega)
  rwa [run_add, h, h] at ok

/-- Every phase of the known six-cycle is inside the new invariant. -/
theorem cycle_six (t : Nat) :
    run 13814 298 (t+6) = run 13814 298 t ∧ Invariant (run 13814 298 t) := by
  have h : run 13814 298 (t+6) = run 13814 298 t := by
    rw [Nat.add_comm, run_add, show run 13814 298 6 = 298 by decide +kernel]
  exact ⟨h, h ▸ enter 298 (t+6) (by omega)⟩

/-- Every maximal run of at least three zeros has 101 immediately
above it. Here j is the low index of the top three zeros of the run.
The next bit being one says that the run ends there. -/
theorem marker {x : Nat} (h : TailOK x) (j : Nat) (stop : x / 2^j % 16 = 8) :
    x / 2^j % 64 = 40 := by
  have a := h.1 (j+1)
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at a
  have b := h.2 j
  omega

/-- At the units end, two trailing zeros suffice. For any k ≥ 2, if
x = 2^k u with u odd, then u is 5 modulo 8, i.e. ends in 101. -/
theorem trailing {x : Nat} (h : Invariant x) (k u : Nat)
    (hk : 2 ≤ k) (odd : u%2 = 1) (fact : x = 2^k * u) : u%8 = 5 := by
  have eq : 2*x / 2^(k-2) = 8*u := by
    have e : 2*x = 2^(k-2) * (8*u) := by
      rw [fact, ← Nat.mul_assoc, ← Nat.pow_succ', ← Nat.mul_assoc,
        show k.succ = k-2+3 by omega, Nat.pow_add]
    rw [e, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  have a := marker h (k-2) (by rw [eq]; omega)
  rw [eq] at a
  omega

/-- The interval where the marker moves can increase the integer.
The cycle then recreates a pair of trailing zeros on the next lap. -/
theorem cycle_example :
    run 13814 298 3 = 948 ∧ 948 = 2^2 * 237 ∧ 237%8 = 5 ∧
    tick 13814 948 = 1403 ∧ run 13814 948 2 = 1789 ∧
    1789%32 = 29 ∧ 948 < 1789 ∧ run 13814 948 6 = 948 := by decide +kernel

theorem least_six : run 13814 298 6 = 298 ∧
    ∀ i : Fin 6, 0 < i.val → run 13814 298 i.val ≠ 298 := by decide +kernel

end SmallMachine13814
