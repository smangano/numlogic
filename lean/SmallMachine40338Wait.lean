import SmallMachine40338Phase

/-!
# A uniform bound for one wait on the two-phase system of 40338

Label each phase and six-bit window. Labels 1 to 7 count down to an
extension, which has label zero. If consecutive labels exceed 7,
the second is at least the first plus one, capped at 14. Label 14
means the window agrees with an ending. Consecutive ending windows
force zeros above the window because the raw scan from C preserves
divisibility by each power of two. So a remainder of width n has an
extension or is an exact ending within n+13 ticks.
-/

namespace SmallMachine40338
open SmallMachineSlow
open SmallMachineRegular (width)
open SmallMachine13814 (flushes restore)
open SmallMachine13814.Sync (after scan_split zerosC fits)

def table0 : List Nat :=
  [14, 14, 2, 0, 4, 0, 8, 13, 1, 9, 3, 0, 2, 0, 3, 1, 2, 6, 4, 0, 10, 0, 3, 2, 1, 8, 11, 0, 4, 0, 3, 1, 7, 3, 2, 0, 9, 0, 3, 7, 1, 5, 3, 0, 2, 0, 3, 1, 2, 8, 4, 0, 4, 0, 3, 2, 1, 8, 3, 0, 4, 0, 3, 1]
def table1 : List Nat :=
  [14, 14, 0, 1, 4, 0, 8, 12, 9, 1, 0, 3, 3, 0, 1, 2, 2, 6, 0, 1, 10, 0, 6, 2, 8, 1, 0, 11, 4, 0, 1, 2, 3, 7, 0, 1, 9, 0, 7, 3, 5, 1, 0, 3, 5, 0, 1, 2, 2, 8, 0, 1, 4, 0, 8, 2, 8, 1, 0, 3, 4, 0, 1, 2]

def label (i : Phase) (r : Nat) : Nat := (if i = 0 then table0 else table1).getD r 0

def grade (p : Pair) : Nat := label p.1 (p.2%64)

private def localOK (i : Phase) (r a b : Nat) : Bool :=
  if a == 0 then r%8 == V i || r%8 == W i
  else if a ≤ 7 then decide (b < a)
  else (decide (b ≤ 7) || decide (min 14 (a+1) ≤ b)) &&
    (decide (a < 14) || r == 0 || r == 1)

private theorem checked : ∀ i : Phase, ∀ x : Fin 128,
    localOK i (x.val%64) (label i (x.val%64)) (label (i+1) (G i x.val % 64)) = true := by
  decide +kernel

private theorem G_mod (i : Phase) (u : Nat) : G i u % 64 = G i (u%128) % 64 := by
  have e := scan_split 7 (scanner i) (u%128) (u/128) (Nat.mod_lt _ (by decide))
  rw [show u%128 + 2^7*(u/128) = u by omega, raw_G, raw_G] at e
  have := (show ∀ j : Phase, (scanner j).val < 2 by decide) i
  omega

theorem label_step (p : Pair) :
    (grade p = 0 → Extension p) ∧
    (0 < grade p → grade p ≤ 7 → grade (step p) < grade p) ∧
    (7 < grade p → 7 < grade (step p) → min 14 (grade p + 1) ≤ grade (step p)) ∧
    (14 ≤ grade p → Ending (win p)) := by
  obtain ⟨i,u⟩ := p
  have h := checked i ⟨u%128, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  rw [show u%128%64 = u%64 by omega, ← G_mod] at h
  change localOK i (u%64) (grade (i,u)) (grade (step (i,u))) = true at h
  generalize grade (i,u) = a at h ⊢
  generalize grade (step (i,u)) = b at h ⊢
  unfold localOK at h
  unfold Extension Ending win
  dsimp only
  split at h
  · simp only [beq_iff_eq, Bool.or_eq_true] at *
    exact ⟨fun _ => by omega, by omega, by omega, by omega⟩
  · split at h
    · simp only [beq_iff_eq, decide_eq_true_eq] at *
      exact ⟨by omega, by omega, by omega, by omega⟩
    · simp only [beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true] at *
      exact ⟨by omega, by omega, by omega, by omega⟩

/-- Avoiding an extension for k transitions requires a label greater than k. -/
private theorem future (p : Pair) (k : Nat) (hk : k ≤ 7)
    (h : ∀ t ≤ k, ¬ Extension (steps p t)) : k < grade p := by
  induction k generalizing p with
  | zero =>
    exact Nat.pos_of_ne_zero (fun z => h 0 (by omega) ((label_step p).1 z))
  | succ k ih =>
    have after := ih (step p) (by omega) (fun t ht => by
      have e := h (1+t) (by omega)
      rw [steps_add] at e
      exact e)
    have nz : grade p ≠ 0 := fun z => h 0 (by omega) ((label_step p).1 z)
    by_cases lo : grade p ≤ 7
    · have := (label_step p).2.1 (by omega) lo
      omega
    · omega

private theorem past (p : Pair) (k : Nat)
    (h : ∀ t ≤ k, 7 < grade (steps p t)) :
    min 14 (8+k) ≤ grade (steps p k) := by
  induction k with
  | zero =>
    have := h 0 (by omega)
    change min 14 8 ≤ grade p
    change 7 < grade p at this
    omega
  | succ k ih =>
    have prev := ih (fun t ht => h t (by omega))
    have later := (label_step (steps p k)).2.2.1 (h k (by omega)) (h (k+1) (by omega))
    rw [steps]
    omega

/-- When V and W are absent through n+13 inclusive, every window
from time 6 through n+6 inclusive agrees with an ending. -/
theorem middle_windows (p : Pair) (n : Nat)
    (avoid : ∀ t ≤ n+13, ¬ Extension (steps p t)) :
    ∀ t ≤ n, Ending (win (steps (steps p 6) t)) := by
  intro t ht
  rw [← steps_add]
  apply (label_step _).2.2.2
  have h := past p (6+t) (fun k hk =>
    future (steps p k) 7 (by omega) (fun j hj => by
      rw [← steps_add]
      exact avoid _ (by omega)))
  omega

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

/-- Six ticks add at most six bits, even for width zero. -/
theorem size_six (p : Pair) : (steps p 6).2 < 64 * 2^width p.2 := by
  have size (t : Nat) : (steps p t).2 < 2^(width p.2 + t) := by
    induction t with
    | zero => exact fits p.2
    | succ t ih => exact growth _ _ ih
  rw [Nat.mul_comm, show 64 = 2^6 by decide, ← Nat.pow_add]
  exact size _

private theorem cut (i : Phase) (u : Nat) (h : Ending (win (i,u))) :
    G i u = G i (u%64) + 32 * scan 13814 2 (u/64) ∧ G i (u%64) ≤ 1 := by
  have table : ∀ i : Phase, ∀ r ∈ [0,1],
      after 6 0 (r ^^^ q i) = 2 ∧ G i r ≤ 1 := by decide +kernel
  have hr : u%64 ∈ [0,1] := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using
      (show u%64 = 0 ∨ u%64 = 1 from h)
  obtain ⟨state,small⟩ := table i _ hr
  refine ⟨?_,small⟩
  have hq := (show ∀ j : Phase, q j < 2^6 by decide) i
  have e := scan_split 6 0 _ ((u ^^^ q i)/2^6)
    (Nat.mod_lt (u ^^^ q i) (Nat.two_pow_pos 6))
  rw [Nat.mod_add_div, Nat.xor_mod_two_pow, Nat.xor_div_two_pow,
    Nat.mod_eq_of_lt hq, Nat.div_eq_of_lt hq, Nat.xor_zero] at e
  change scan 13814 0 (u ^^^ q i) = scan 13814 0 (u%64 ^^^ q i) % 64 +
    64 * scan 13814 (after 6 0 (u%64 ^^^ q i)) (u/64) at e
  rw [state, ← restore, ← restore] at e
  unfold G at *
  omega

private theorem high_part (p : Pair) (h : Ending (win p)) (hs : Ending (win (step p))) :
    scan 13814 2 (p.2/64) = 2 * ((step p).2/64) := by
  obtain ⟨e,small⟩ := cut p.1 p.2 h
  have a : (step p).2%64 ≤ 1 := by
    change (step p).2%64 = 0 ∨ (step p).2%64 = 1 at hs
    omega
  change (step p).2 = _ at e
  omega

/-- Consecutive ending windows force trailing zeros above the first window. -/
theorem ending_zeros (p : Pair) (n : Nat) (h : ∀ t ≤ n, Ending (win (steps p t))) :
    2^n ∣ p.2/64 := by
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
theorem force_ending (p : Pair) (n : Nat) (size : p.2 < 64 * 2^n)
    (h : ∀ t ≤ n, Ending (win (steps p t))) : Ending p := by
  have lt : p.2 < 64 := by
    apply Classical.byContradiction
    intro he
    have := Nat.le_of_dvd (show 0 < p.2/64 by omega) (ending_zeros p n h)
    omega
  have e : Ending (win p) := h 0 (by omega)
  rw [win, Nat.mod_eq_of_lt lt] at e
  exact e

/-- Without an extension in the entire interval the remainder at
tick 6 is already an exact ending. -/
theorem ending_at_six (p : Pair)
    (avoid : ∀ t ≤ width p.2 + 13, ¬ Extension (steps p t)) :
    Ending (steps p 6) :=
  force_ending _ _ (size_six p) (middle_windows p _ avoid)

/-- From an arbitrary phase and remainder of width n, there is an
extension or an exact ending by tick n+13. -/
theorem later_wait (p : Pair) : ∃ t ≤ width p.2 + 13, Event (steps p t) := by
  by_cases h : ∃ t ≤ width p.2 + 13, Extension (steps p t)
  · obtain ⟨t,ht,ext⟩ := h
    exact ⟨t,ht,.inr ext⟩
  · exact ⟨6,by omega,.inl (ending_at_six p (fun t ht e => h ⟨t,ht,e⟩))⟩

theorem first_event (p : Pair) :
    ∃ t ≤ width p.2 + 13, Event (steps p t) ∧ ∀ s < t, ¬ Event (steps p s) := by
  obtain ⟨k,hk,e⟩ := later_wait p
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ s < k, Event (steps p s)
    · obtain ⟨s,hs,ev⟩ := h
      exact ih s hs (by omega) ev
    · exact ⟨k,hk,e,fun s hs hit => h ⟨s,hs,hit⟩⟩

end SmallMachine40338
