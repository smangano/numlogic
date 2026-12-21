import SmallMachineSlow

/-!
# A ten-bit rank for machine 315

A marked residue is a nonzero multiple of four modulo 1024. The rank
never increases, and drops strictly at every visit to a marked residue.
The kernel checks the actual scanner on every eleven-bit input.
-/

namespace SmallMachine315
open SmallMachineSlow

/-- One hex digit per residue. The bottom right digit is for residue
0 and each line stores 64 ranks. To regenerate, use `rank` after the
22 rounds in `experiments/SmallMachine315Evidence.py`, packed as
`sum(r << (4*i) for i, r in enumerate(rank))`. The proof checks the
inequalities directly and does not depend on how the ranks were found. -/
private def packed : Nat := [
    0xa2a30202a2a120232023060220210204a2a10202a2a120232021020220212027,
    0x4043020240412023202308022021020640410202404120232021020220210206,
    0xa2a10202a2a120232021060220210204a2a10202a2a120232021020220212025,
    0x4041020240412023202104022021020440410202404120232021020220212029,
    0x6063020260612023202304022021020460610202606120232021020220212027,
    0x404302024041202320232a242023020440410202404320232021040220210208,
    0x6061020260612025202104022021020460610202606320232021020220212025,
    0x404102024041202520210602202102044041020240412023202102022021020a,
    0xa2a10202a2a120232021060220210204a2a10202a2a120234041020240412025,
    0x4041020240412023202108022021020640410202404120232021020220210206,
    0xa2a10202a2a120232021060220210204a2a10202a2a320232021020420212025,
    0x6061020260612023202104042021020460610202606120232021020220212027,
    0x8081020280812023202104022021020480810202808120234041020240412025,
    0x4041020240412023202108042021020440410202404120232021040220210208,
    0x8081020280812023202104022021020480810202808120232021020220212025,
    0x606102026061202320210602202102066061020260612023202102022021222a]
    |>.foldl (fun n d => (n <<< 256) + d) 0

def rank (x : Nat) : Nat := (packed >>> (4 * (x % 1024))) % 16

private theorem finite_check :
    ∀ x ∈ List.range 2048,
      rank (tick 315 x) + (if x % 1024 ≠ 0 ∧ x % 4 = 0 then 1 else 0) ≤ rank x ∧
      rank x ≤ 10 := by
  decide +kernel

/-- As in SmallMachineFactors, higher input bits leave all earlier
emissions unchanged. This includes the padded zero tail. -/
private theorem scan_low (n : Nat) (q : State) (x y : Nat)
    (eq : x % 2^n = y % 2^n) : scan 315 q x % 2^n = scan 315 q y % 2^n := by
  induction n generalizing q x y with
  | zero => rw [Nat.pow_zero]; omega
  | succ n ih =>
    rw [Nat.pow_succ'] at eq ⊢
    have bits : low x = low y := by
      apply Fin.ext
      change x % 2 = y % 2
      rw [← Nat.mod_mul_right_mod x 2 (2^n), eq, Nat.mod_mul_right_mod]
    have halves : x / 2 % 2^n = y / 2 % 2^n := by
      rw [← Nat.mod_mul_right_div_self, eq, Nat.mod_mul_right_div_self]
    have out_low (b z : Nat) (hb : b < 2) :
        (b + 2*z) % (2*2^n) = b + 2*(z % 2^n) := by
      rw [Nat.mod_mul, show (b+2*z)%2 = b by omega, show (b+2*z)/2 = z by omega]
    have hf : Flushes 315 := by decide +kernel
    have ho : out 315 q (low y) < 2 := Nat.mod_lt _ (by decide)
    rw [scan_step hf q x, scan_step hf q y, bits, out_low _ _ ho, out_low _ _ ho, ih _ _ _ halves]

private theorem lifts (x : Nat) :
    rank (tick 315 x) + (if x % 1024 ≠ 0 ∧ x % 4 = 0 then 1 else 0) ≤ rank x ∧
    rank x ≤ 10 := by
  have h := finite_check (x % 2048) (List.mem_range.mpr (by omega))
  have scan_eq : scan 315 0 x % 2048 = scan 315 0 (x % 2048) % 2048 :=
    scan_low 11 0 x (x % 2048) (Nat.mod_mod x 2048).symm
  have ht : tick 315 x % 1024 = tick 315 (x % 2048) % 1024 := by
    unfold tick
    omega
  unfold rank at h ⊢
  rw [show x % 2048 % 1024 = x % 1024 by omega, show x % 2048 % 4 = x % 4 by omega, ← ht] at h
  exact h

theorem rank_step (x : Nat) :
    rank (tick 315 x) + (if x % 1024 ≠ 0 ∧ x % 4 = 0 then 1 else 0) ≤ rank x :=
  (lifts x).1

theorem rank_le (x : Nat) : rank x ≤ 10 := (lifts x).2

end SmallMachine315
