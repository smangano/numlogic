import SmallMachine13814Motion
import SmallMachine13814Defect
import SmallMachine13814Streak
import SmallMachine13814Gap

/-!
# Entry into the reduced 13814 transition system

The common part of the return proof and the potential certificate.
Claude's entry argument finds a tail with fixed climb bit and gap at most
one. From that point the actual frame follows a deterministic signed
height update. These lemmas do not assert boundedness or a return.
-/

namespace SmallMachine13814.Sync
open SmallMachineSlow

/-- Phase, signed barrier height and gap. -/
abbrev Frame := Phase × Int × Nat

def move (d : Bit) (s : Frame) : Frame :=
  let (i,h,g) := s
  let a := refState i (h%10).toNat
  let arr := if g = 0 then a else if a = 1 then 2 else 1
  if arr = 2 then (i+1,h-1,0)
  else (i+1,h+1,if d = 1 then g else 1-g)

def shiftHeight (k : Int) (s : Frame) : Frame :=
  (s.1,s.2.1 + 10*k,s.2.2)

theorem shift_move (d : Bit) (k : Int) (s : Frame) :
    move d (shiftHeight k s) = shiftHeight k (move d s) := by
  obtain ⟨i,h,g⟩ := s
  simp only [move, shiftHeight, show (h+10*k)%10 = h%10 by omega]
  generalize (if g = 0 then refState i (h%10).toNat
    else if refState i (h%10).toNat = 1 then 2 else 1) = arr
  split <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega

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
def Quiet (p : Pair) (d : Bit) : Prop :=
  ∀ t, let r := steps p t
       atCell r (height r) = 1 →
         wire r (height r+1) = d ∧ (Wall r (height r) → d = 1)

theorem Quiet.shift {p : Pair} {d : Bit} (h : Quiet p d) (k : Nat) :
    Quiet (steps p k) d := by
  intro t
  rw [← steps_add]
  exact h (k+t)

private theorem Quiet.climb {p : Pair} {d : Bit} (h : Quiet p d)
    (a : atCell p (height p) = 1) : Barrier (step p) (height p+1) := by
  obtain ⟨e,safe⟩ := h 0 a
  exact barrier_B (height_spec p) a (fun w => e.trans (safe w))

theorem quiet_tail (p : Pair) : ∃ k d, Quiet (steps p k) d := by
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

noncomputable def barrierGap (p : Pair) := gap p (height p)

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

theorem small_tail {p : Pair} {d : Bit} (h : Quiet p d) :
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

theorem stays_small {p : Pair} {d : Bit} (h : Quiet p d)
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

noncomputable def frame (p : Pair) : Frame := (p.1,↑(height p),barrierGap p)

theorem frame_step {p : Pair} {d : Bit} (h : Quiet p d)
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

theorem bounded_prefix (p : Pair) (n : Nat) :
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

end SmallMachine13814.Sync
