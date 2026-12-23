import SmallMachine13814Grammar
import SmallMachineRegular

/-! # Complete six-tick classification of the integer machine 13814 -/

namespace SmallMachine13814.Columns
open SmallMachineSlow
open SmallMachineRegular (width width_pos)

def phases (x : Nat) : Row :=
  ⟨x, run 13814 x 1, run 13814 x 2, run 13814 x 3, run 13814 x 4, run 13814 x 5⟩

/-- Connect the six simultaneous raw equations directly to the tick
which discards one wire. The sixth equation closes the cycle. -/
theorem holds_iff (v : Row) : Holds start v ↔
    v = phases v.a ∧ run 13814 v.a 6 = v.a := by
  cases v
  have cancel (a b : Nat) : 2*a = 2*b ↔ a = b := by omega
  simp [Holds, start, ← restore, phases, run, cancel]
  grind

def Member (x : Nat) (v : Row) : Prop :=
  x = v.a ∨ x = v.b ∨ x = v.c ∨ x = v.d ∨ x = v.e ∨ x = v.f

theorem member_iff (x : Nat) (v : Row) :
    Member x v ↔ ∃ w, Rotation w v ∧ x = w.a := by
  simp only [Rotation, or_and_right, exists_or, exists_eq_left]
  rfl

/-- A generated row in any of its six orientations gives the actual
successive values starting with its first coordinate. -/
theorem realized {v y : Row} (t : Tail y) (rot : Rotation v (cycle y)) :
    v = phases v.a ∧ run 13814 v.a 6 = v.a :=
  (holds_iff _).mp ((start_iff v).mpr (.inr (.inr ⟨y,t,rot⟩)))

theorem solutions (x : Nat) : run 13814 x 6 = x ↔
    x = 0 ∨ x = 1 ∨ ∃ y, Tail y ∧ Member x (cycle y) := by
  constructor
  · intro ret
    have h := (start_iff _).mp ((holds_iff (phases x)).mpr ⟨rfl,ret⟩)
    rcases h with h|h|⟨y,t,r⟩
    · exact .inl (congrArg Six.a h)
    · exact .inr (.inl (congrArg Six.a h))
    · exact .inr (.inr ⟨y,t,(member_iff ..).mpr ⟨_,r,rfl⟩⟩)
  · rintro (rfl|rfl|⟨y,t,h⟩)
    · decide +kernel
    · decide +kernel
    · obtain ⟨v,r,rfl⟩ := (member_iff ..).mp h
      exact (realized t r).2

def LeastSix (x : Nat) : Prop :=
  run 13814 x 6 = x ∧ ∀ j, 0 < j → j < 6 → run 13814 x j ≠ x

/-- All six residues modulo 32 are different, even before using any
information about the high part. -/
private theorem separate {v y : Row} (h : Rotation v (cycle y)) :
    v.b ≠ v.a ∧ v.c ≠ v.a ∧ v.d ≠ v.a ∧ v.e ≠ v.a ∧ v.f ≠ v.a := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [cycle, base, join, Six.rot] <;> omega

theorem least_six_iff (x : Nat) :
    LeastSix x ↔ ∃ y, Tail y ∧ Member x (cycle y) := by
  constructor
  · rintro ⟨ret,least⟩
    rcases (solutions x).mp ret with rfl|rfl|h
    · exact False.elim (least 2 (by decide) (by decide) (by decide +kernel))
    · exact False.elim (least 2 (by decide) (by decide) (by decide +kernel))
    · exact h
  · rintro ⟨y,t,h⟩
    obtain ⟨v,r,rfl⟩ := (member_iff ..).mp h
    obtain ⟨e,ret⟩ := realized t r
    refine ⟨ret, fun j hj hj' => ?_⟩
    have d := separate r
    rw [e] at d
    change run 13814 v.a 1 ≠ v.a ∧ run 13814 v.a 2 ≠ v.a ∧
      run 13814 v.a 3 ≠ v.a ∧ run 13814 v.a 4 ≠ v.a ∧ run 13814 v.a 5 ≠ v.a at d
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact d.1
    · exact d.2.1
    · exact d.2.2.1
    · exact d.2.2.2.1
    · exact d.2.2.2.2

/-- Binary width of the largest of the six successive integer values. -/
def peak (x : Row) : Nat :=
  max x.a (max x.b (max x.c (max x.d (max x.e x.f))))

def maxWidth (x : Nat) := width (peak (phases x))

private theorem turn_peak (x : Row) : peak x.rot = peak x := by
  simp only [peak, Six.rot]
  omega

private theorem same_peak {v x : Row} (h : Rotation v x) : peak v = peak x := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [turn_peak]

private theorem high_part (v x : Row) (hv : peak v < 32) :
    peak (join 32 v x) / 32 = peak x := by
  have step (a b : Nat) : max a b / 32 = max (a/32) (b/32) := by omega
  have drop (a b : Nat) (ha : a < 32) : (a+32*b)/32 = b := by omega
  simp only [peak, Nat.max_lt] at hv
  obtain ⟨a,b,c,d,e,f⟩ := hv
  simp only [peak, join, step, drop _ _ a, drop _ _ b, drop _ _ c,
    drop _ _ d, drop _ _ e, drop _ _ f]

private theorem five_more {z : Nat} (h : 0 < z/32) :
    width z = width (z/32) + 5 := by
  rw [width, if_neg (by omega), width, if_neg (by omega),
    width, if_neg (by omega), width, if_neg (by omega),
    width, if_neg (by omega)]
  simp only [Nat.div_div_eq_div_mul]

private theorem grow (v x : Row) (hv : peak v < 32) (hx : 0 < width (peak x)) :
    width (peak (join 32 v x)) = width (peak x) + 5 := by
  have e := high_part v x hv
  rw [five_more (by rw [e]; exact width_pos.mp hx), e]

private theorem plusL {y : Row} (hy : 0 < width (peak y)) :
    width (peak (extendL y)) = width (peak y) + 5 := by
  rw [extendL, grow _ _ (by decide +kernel) (by simpa only [turn_peak] using hy),
      turn_peak, turn_peak]

private theorem plusR {y : Row} (hy : 0 < width (peak y)) :
    width (peak (extendR y)) = width (peak y) + 5 := by
  rw [extendR, grow _ _ (by decide +kernel) (by simpa only [turn_peak] using hy),
      turn_peak, turn_peak, turn_peak]

private theorem tail_width {y : Row} (ht : Tail y) :
    ∃ k : Nat, width (peak y) = 1+5*k ∨ width (peak y) = 4+5*k := by
  induction ht with
  | a => exact ⟨0, .inl (by decide +kernel)⟩
  | b => exact ⟨0, .inl (by decide +kernel)⟩
  | c => exact ⟨0, .inr (by decide +kernel)⟩
  | l _ ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+1,?_⟩
    rw [plusL (by omega)]
    omega
  | r _ ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+1,?_⟩
    rw [plusR (by omega)]
    omega

private theorem construct {z : Row} (t : Tail z) (hz : 0 < width (peak z)) (k : Nat) :
    ∃ x, LeastSix x ∧ maxWidth x = width (peak z) + 5*k + 5 := by
  have build : ∃ y, Tail y ∧ width (peak y) = width (peak z) + 5*k := by
    induction k with
    | zero => exact ⟨z,t,by simp⟩
    | succ k ih =>
      obtain ⟨y,ty,w⟩ := ih
      exact ⟨extendL y, .l ty, by rw [plusL (by omega), w]; omega⟩
  obtain ⟨y,ty,w⟩ := build
  refine ⟨(cycle y).a, (least_six_iff _).mpr ⟨y,ty,.inl rfl⟩, ?_⟩
  have e := (realized (v := cycle y) ty (.inl rfl)).1
  rw [maxWidth, ← e, cycle, grow _ _ (by decide +kernel) (by omega), w]

/-- No missing widths in either progression, and no other maximum
widths for orbits of least period six. -/
theorem maximum_widths (n : Nat) :
    (∃ x, LeastSix x ∧ maxWidth x = n) ↔
      ∃ k : Nat, n = 6+5*k ∨ n = 9+5*k := by
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨y,ty,mem⟩ := (least_six_iff x).mp h
    obtain ⟨v,r,rfl⟩ := (member_iff ..).mp mem
    obtain ⟨k,w⟩ := tail_width ty
    refine ⟨k,?_⟩
    rw [maxWidth, ← (realized ty r).1, same_peak r,
      cycle, grow _ _ (by decide +kernel) (by omega)]
    omega
  · rintro ⟨k,rfl|rfl⟩
    · have h : width (peak shortA) = 1 := by decide +kernel
      obtain ⟨x,hx,w⟩ := construct .a (by omega) k
      exact ⟨x,hx,by omega⟩
    · have h : width (peak long) = 4 := by decide +kernel
      obtain ⟨x,hx,w⟩ := construct .c (by omega) k
      exact ⟨x,hx,by omega⟩

/-- A width missing from the early sample. Five left extensions of
the long ending give this cycle in the orientation starting at 29 mod 32. -/
theorem example_34 :
    let x := 3950958333
    phases x = ⟨3950958333,4103465258,4217108151,5765377865,12614033332,14273029499⟩ ∧
    LeastSix x ∧ maxWidth x = 34 := by
  dsimp only
  refine ⟨?_, (least_six_iff _).mpr
    ⟨_,.l (.l (.l (.l (.l .c)))),.inl rfl⟩, ?_⟩ <;> decide +kernel

end SmallMachine13814.Columns
