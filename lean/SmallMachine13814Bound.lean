import SmallMachine13814Drift

/-!
# Every unparsed 13814 remainder has a bounded barrier

Claude's Theorem A. No digits are removed in this file. First pass to
a suffix with one kind of climb. Then minimize the gap on that suffix.
A minimum above one would force an endless climbing streak. At gap at
most one, lift the finite no-drift calculation to the actual orbit.
-/

namespace SmallMachine13814.Sync
open SmallMachineSlow

private theorem frame_walk {p : Pair} {d : Bit} (h : Quiet p d)
    (sm : barrierGap p ≤ 1) (t : Nat) :
    frame (steps p t) = walk d (frame p) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [steps, frame_step (h.shift t) (stays_small h sm t), ih, walk]

private theorem height_eq_15 {p : Pair} {d : Bit} (h : Quiet p d)
    (sm : barrierGap p ≤ 1) :
    height (steps p 15) = height (steps p 9) := by
  have eq : frame (steps p 15) = frame (steps p 9) := by
    rw [frame_walk h sm, frame_walk h sm]
    exact walk_eq d _ _ _ (height_spec p).1 sm
  exact Int.ofNat_inj.mp (congrArg (fun s : Frame => s.2.1) eq)

/-- The height of an unparsed orbit is eventually periodic with
period dividing six. No common starting time is assumed. -/
theorem height_repeat (p : Pair) :
    ∃ start, ∀ t ≥ start, height (steps p (t+6)) = height (steps p t) := by
  obtain ⟨k,d,h⟩ := quiet_tail p
  obtain ⟨j,sm⟩ := small_tail h
  refine ⟨k+j+9,?_⟩
  intro t ht
  let n := t-(k+j+9)
  have q := h.shift j
  have eq := height_eq_15 (q.shift n) (stays_small q sm n)
  simp only [← steps_add] at eq
  rw [show k+j+n+15 = t+6 by unfold n; omega,
    show k+j+n+9 = t by unfold n; omega] at eq
  exact eq

/-- Theorem A. The bound is per starting pair and holds at every time. -/
theorem height_bounded (p : Pair) : ∃ M, ∀ t, height (steps p t) ≤ M := by
  obtain ⟨start,rep⟩ := height_repeat p
  obtain ⟨M,h⟩ := bounded_prefix p (start+6)
  refine ⟨M,?_⟩
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases lt : t < start+6
    · exact h t lt
    · rw [show t = t-6+6 by omega, rep (t-6) (by omega)]
      exact ih _ (by omega)

end SmallMachine13814.Sync
