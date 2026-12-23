import SmallMachine13814Motion
import SmallMachine13814Defect
import SmallMachine13814Streak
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

theorem defect_steps (p : Pair) (t : Nat) : defect (steps p t) ≤ defect p := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => exact Nat.le_trans (defect_step _) ih

private theorem minimum_tail (f : Pair → Nat) (p : Pair) :
    ∃ k, ∀ t, f (steps p k) ≤ f (steps (steps p k) t) := by
  obtain ⟨_,⟨k,rfl⟩,least⟩ := least_value
    (P := fun n => ∃ t, f (steps p t) = n) ⟨_,0,rfl⟩
  exact ⟨k,fun t => least _ ⟨k+t,steps_add p k t ▸ rfl⟩⟩

/-- The bit just above the barrier is fixed on all B arrivals.
The exceptional transition with a zero and a higher one is excluded. -/
private def Quiet (p : Pair) (d : Bit) : Prop :=
  ∀ t, let r := steps p t
       atCell r (height r) = 1 →
         wire r (height r+1) = d ∧ (Wall r (height r) → d = 1)

private theorem Quiet.shift {p : Pair} {d : Bit} (h : Quiet p d) (k : Nat) :
    Quiet (steps p k) d := by
  intro t
  rw [← steps_add]
  exact h (k+t)

private theorem Quiet.climb {p : Pair} {d : Bit} (h : Quiet p d)
    (a : atCell p (height p) = 1) : Barrier (step p) (height p+1) := by
  obtain ⟨e,safe⟩ := h 0 a
  exact barrier_B (height_spec p) a (fun w => e.trans (safe w))

private theorem quiet_tail (p : Pair) : ∃ k d, Quiet (steps p k) d := by
  obtain ⟨k,least⟩ := minimum_tail defect p
  by_cases top : ∃ t, ¬ Wall (steps (steps p k) t) (height (steps (steps p k) t))
  · obtain ⟨t,ht⟩ := top
    refine ⟨k+t,0,?_⟩
    rw [← steps_add] at ht
    have none (s : Nat) : ¬ Wall (steps (steps p (k+t)) s)
        (height (steps (steps p (k+t)) s)) := by
      induction s with
      | zero => exact ht
      | succ s ih => exact top_stays ih
    exact fun s _ => ⟨top_wire (none s) (Nat.le_succ _), fun w => absurd w (none s)⟩
  · refine ⟨k,1,?_⟩
    intro t r a
    have wall := Classical.byContradiction (fun n => top ⟨t,n⟩)
    refine ⟨?_,fun _ => rfl⟩
    apply (show ∀ z : Bit, z ≠ 0 → z = 1 by decide) _
    intro z
    have drop := defect_E (height_spec _) a wall z
    exact Nat.not_lt_of_ge (Nat.le_trans (defect_steps (steps p k) t) (least (t+1))) drop

private noncomputable def barrierGap (p : Pair) := gap p (height p)

private theorem fall {p : Pair} (a : atCell p (height p) = 2) :
    barrierGap (step p) ≤ barrierGap p - 2 := by
  unfold barrierGap
  rw [height_eq (barrier_C (height_spec p) a).2]
  exact gap_C (height_spec p) a

private theorem rise {p : Pair} {d : Bit} (h : Quiet p d)
    (a : atCell p (height p) = 1) :
    barrierGap (step p) ≤ max (barrierGap p) 1 := by
  unfold barrierGap
  rw [height_eq (h.climb a)]
  exact gap_B (height_spec p) a (h.climb a)

private theorem small_tail {p : Pair} {d : Bit} (h : Quiet p d) :
    ∃ k, barrierGap (steps p k) ≤ 1 := by
  obtain ⟨k,least⟩ := minimum_tail barrierGap p
  refine ⟨k, Nat.le_of_not_gt ?_⟩
  intro big
  let r := steps p k
  have climb (t : Nat) (e : barrierGap (steps r t) = barrierGap r) :
      atCell (steps r t) (height (steps r t)) = 1 := by
    rcases arrival (height_spec (steps r t)) with a|a
    · exact a
    · have low : barrierGap r ≤ barrierGap (step (steps r t)) := least (t+1)
      have high := fall a
      change 1 < barrierGap r at big
      omega
  have streak (t : Nat) : barrierGap (steps r t) = barrierGap r ∧
      height (steps r t) = height r + t := by
    induction t with
    | zero => exact ⟨rfl,rfl⟩
    | succ t ih =>
      have a := climb t ih.1
      have q := (h.shift k).shift t
      rw [steps]
      constructor
      · apply Nat.le_antisymm _ (least (t+1))
        have high := rise q a
        rw [ih.1, Nat.max_eq_left (Nat.le_of_lt big)] at high
        exact high
      · rw [height_eq (q.climb a), ih.2, Nat.add_assoc]
  apply no_climb r (height r) d
  intro t
  obtain ⟨e,b⟩ := streak t
  rw [← b]
  have a := climb t e
  exact ⟨height_spec _,a,(h.shift k t a).1⟩

private theorem stays_small {p : Pair} {d : Bit} (h : Quiet p d)
    (sm : barrierGap p ≤ 1) (t : Nat) : barrierGap (steps p t) ≤ 1 := by
  induction t with
  | zero => exact sm
  | succ t ih =>
    rw [steps]
    rcases arrival (height_spec (steps p t)) with a|a
    · have := rise (h.shift t) a
      omega
    · have := fall a
      omega

private noncomputable def frame (p : Pair) : Frame := (p.1,↑(height p),barrierGap p)

private theorem frame_step {p : Pair} {d : Bit} (h : Quiet p d)
    (sm : barrierGap p ≤ 1) : frame (step p) = move d (frame p) := by
  have a := gap_arrival (height_spec p) sm
  unfold barrierGap at sm
  simp only [frame, move, barrierGap, show ((↑(height p) : Int)%10).toNat = height p%10 by omega,
    ← a]
  rcases arrival (height_spec p) with ar|ar
  · have hb := h.climb ar
    rw [ar, if_neg (by decide), height_eq hb, gap_exact (height_spec p) ar hb sm,
      show wire p (height p+1) = d from (h 0 ar).1]
    rfl
  · obtain ⟨pos,hb⟩ := barrier_C (height_spec p) ar
    have le := gap_C (height_spec p) ar
    rw [ar, if_pos rfl, height_eq hb, show gap (step p) (height p-1) = 0 by omega,
      show (↑(height p-1) : Int) = ↑(height p)-1 by omega]
    rfl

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

private theorem bounded_prefix (p : Pair) (n : Nat) :
    ∃ M, ∀ t < n, height (steps p t) ≤ M := by
  induction n with
  | zero => exact ⟨0,fun t h => False.elim (Nat.not_lt_zero t h)⟩
  | succ n ih =>
    obtain ⟨M,h⟩ := ih
    refine ⟨max M (height (steps p n)),?_⟩
    intro t lt
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|l
    · exact Nat.le_max_right _ _
    · exact Nat.le_trans (h t l) (Nat.le_max_left _ _)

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
