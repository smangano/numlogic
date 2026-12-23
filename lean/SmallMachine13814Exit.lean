import SmallMachine13814Phase

/-!
# Turning ending residues into exact endings on 13814

State C transmits the first one in the high part. If two consecutive
windows look like endings, the later high part is the previous raw scan
from C divided exactly by two. Thus n such transitions certify n actual
zero bits above the original window.
-/

namespace SmallMachine13814.Sync
open SmallMachineSlow
open SmallMachineRegular (width)

private theorem growth (p : Pair) (m : Nat) (h : p.2 < 2^m) : (step p).2 < 2^(m+1) := by
  change tick 13814 (p.2 ^^^ q p.1) < 2^(m+1)
  have hq := (show ∀ i : Phase, q i < 2 by decide) p.1
  cases m with
  | zero =>
    rw [show p.2 = 0 by omega, Nat.zero_xor]
    exact (show ∀ i : Phase, tick 13814 (q i) < 2 by decide +kernel) p.1
  | succ m =>
    have hq' : q p.1 < 2^(m+1) := by
      have := Nat.two_pow_pos m
      rw [Nat.pow_succ]
      omega
    have e := scan_split (m+1) 0 _ 0 (Nat.xor_lt_two_pow h hq')
    rw [Nat.mul_zero, Nat.add_zero, scan_zero, ← restore] at e
    have small : ∀ s : State, flush 13814 s ≤ 2 := by decide
    have le := Nat.mul_le_mul_left (2^(m+1)) (small (after (m+1) 0 (p.2 ^^^ q p.1)))
    have lt := Nat.mod_lt (scan 13814 0 (p.2 ^^^ q p.1)) (Nat.two_pow_pos (m+1))
    rw [Nat.pow_succ]
    omega

/-- The first twelve ticks can add at most twelve bits, even for width zero. -/
theorem size_twelve (p : Pair) : (steps p 12).2 < 4096 * 2^width p.2 := by
  have size (t : Nat) : (steps p t).2 < 2^(width p.2 + t) := by
    induction t with
    | zero => exact fits p.2
    | succ t ih => exact growth _ _ ih
  rw [Nat.mul_comm, show 4096 = 2^12 by decide, ← Nat.pow_add]
  exact size _

private theorem cut (i : Phase) (u : Nat) (h : Ending (win (i,u))) :
    G i u = G i (u%4096) + 2048 * scan 13814 2 (u/4096) ∧ G i (u%4096) ≤ 13 := by
  have table : ∀ i : Phase, ∀ r ∈ [0,1,L i],
      after 12 0 (r ^^^ q i) = 2 ∧ G i r ≤ 13 := by decide +kernel
  have hr : u%4096 ∈ [0,1,L i] := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using
      (show u%4096 = 0 ∨ u%4096 = 1 ∨ u%4096 = L i from h)
  obtain ⟨state,small⟩ := table i _ hr
  refine ⟨?_,small⟩
  have hq := (show ∀ j : Phase, q j < 2^12 by decide) i
  have e := scan_split 12 0 _ ((u ^^^ q i)/2^12)
    (Nat.mod_lt (u ^^^ q i) (Nat.two_pow_pos 12))
  rw [Nat.mod_add_div, Nat.xor_mod_two_pow, Nat.xor_div_two_pow,
    Nat.mod_eq_of_lt hq, Nat.div_eq_of_lt hq, Nat.xor_zero] at e
  change scan 13814 0 (u ^^^ q i) = scan 13814 0 (u%4096 ^^^ q i) % 4096 +
    4096 * scan 13814 (after 12 0 (u%4096 ^^^ q i)) (u/4096) at e
  rw [state, ← restore, ← restore] at e
  unfold G at *
  omega

private theorem high_part (p : Pair) (h : Ending (win p)) (hs : Ending (win (step p))) :
    scan 13814 2 (p.2/4096) = 2 * ((step p).2/4096) := by
  obtain ⟨e,small⟩ := cut p.1 p.2 h
  have b := (show ∀ i : Phase, L i ≤ 13 by decide) (step p).1
  have a : (step p).2%4096 ≤ 13 := by
    change (step p).2%4096 = 0 ∨ (step p).2%4096 = 1 ∨ (step p).2%4096 = L (step p).1 at hs
    omega
  change (step p).2 = _ at e
  omega

/-- Consecutive ending windows force trailing zeros above the first window. -/
theorem ending_zeros (p : Pair) (n : Nat) (h : ∀ t ≤ n, Ending (win (steps p t))) :
    2^n ∣ p.2/4096 := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have d := ih (step p) (fun t ht => by
      have e := h (1+t) (by omega)
      rw [steps_add] at e
      exact e)
    rw [← zerosC, high_part p (h 0 (by omega)) (h 1 (by omega)), Nat.pow_succ']
    exact Nat.mul_dvd_mul_left _ d

/-- In the available width all these zero bits exhaust the high part. -/
theorem force_ending (p : Pair) (n : Nat) (size : p.2 < 4096 * 2^n)
    (h : ∀ t ≤ n, Ending (win (steps p t))) : Ending p := by
  have lt : p.2 < 4096 := by
    apply Classical.byContradiction
    intro he
    have := Nat.le_of_dvd (show 0 < p.2/4096 by omega) (ending_zeros p n h)
    omega
  have e : Ending (win p) := h 0 (by omega)
  rw [win, Nat.mod_eq_of_lt lt] at e
  exact e

end SmallMachine13814.Sync
