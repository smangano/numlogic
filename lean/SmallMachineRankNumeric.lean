import SmallMachineRankGuard

/-!
# Ordinary numerical order as a two-state comparison

Read the units bits first and treat missing bits as zeros. State 1
records that the first word was larger at the most recent unequal
column. A new unequal column overrides the old state, since it is
more significant than all the columns read so far.

The guard [false,true] has full Link. Its two bits can surround any
middle word, still giving full Link with a canonical high end.
-/
namespace SmallMachineRank.Low.Numeric
open SmallMachineU.EnvelopeLower

def step (s : Fin 2) (a b : Option Bool) : Fin 2 :=
  match a.getD false, b.getD false with
  | true, false => 1
  | false, true => 0
  | _, _ => s

def D : DFA Bool 2 := ⟨0,step,fun s => s = 1⟩

def R (x y : Nat) : Prop := y < x

private theorem left (s : Fin 2) (x : Bool) (u : List Bool) :
    scan D s (x :: u) [] = scan D (step s (some x) none) u [] := by
  cases u <;> rfl

/-- Starting in state 1 breaks ties in favor of the first track.
This identity also covers padded words and the empty string. -/
theorem scan_value (s : Fin 2) (u v : List Bool) :
    scan D s u v = 1 ↔ value v < value u + s.val := by
  induction u generalizing s v with
  | nil =>
    induction v generalizing s with
    | nil =>
      change s = 1 ↔ 0 < 0 + s.val
      omega
    | cons y v ih =>
      change scan D (step s none (some y)) [] v = 1 ↔ _
      rw [ih,value]
      cases y <;> simp [step,value] <;> omega
  | cons x u ih =>
    cases v with
    | nil =>
      rw [left,ih,value]
      cases x <;> simp [step,value] <;> omega
    | cons y v =>
      change scan D (step s (some x) (some y)) u v = 1 ↔ _
      rw [ih,value,value]
      cases x <;> cases y <;> simp [step] <;> omega

theorem accepts (x y : Nat) : D.Accepts (bits x) y ↔ y < x := by
  change scan D 0 (bits x) (bits y) = 1 ↔ _
  rw [scan_value,value_bits,value_bits]
  rfl

theorem ok : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y) :=
  fun x y _ _ => accepts x y

theorem regular : Regular R := ⟨2,D,ok⟩

theorem trans : Trans R :=
  fun _ _ _ _ _ _ h k => Nat.lt_trans k h

theorem wf : WellFounded (Edge R) :=
  Subrelation.wf (fun h => h.2.2) Nat.lt_wfRel.wf

private theorem equal_bits (s : Fin 2) (v : List Bool) : scan D s v v = s := by
  induction v with
  | nil => rfl
  | cons b v ih => cases b <;> exact ih

/-- The reply starts with 1, copies the arbitrary middle, and ends
with 1 for state 0 or 0 for state 1. Link allows every equal-length
reply, even one whose final bit is zero. -/
theorem wrap_full (v : List Bool) (s t : Fin 2) :
    Link D ([false] ++ v ++ [true]) s t := by
  refine ⟨[true] ++ v ++ [decide (t = 0)],by simp,?_⟩
  rw [scan_append _ _ _ _ _ _ (by simp),scan_append D s [false] v [true] v rfl]
  change scan D (scan D 0 v v) [true] [decide (t = 0)] = t
  rw [equal_bits]
  have cases_t : t = 0 ∨ t = 1 := by omega
  rcases cases_t with rfl | rfl <;> rfl

theorem guard_full (s t : Fin 2) : Link D [false,true] s t :=
  wrap_full [] s t

theorem wrap_link (v : List Bool) :
    Link D ([false] ++ v ++ [true]) = Link D [false,true] := by
  funext s t
  exact propext (iff_of_true (wrap_full v s t) (guard_full s t))

theorem wraps : Guard.Wraps D 2 [false,true] :=
  fun v => ⟨[false],[true],Nat.le_refl _,rfl,wrap_link v⟩

/-- For this order every seed excludes the guarded pattern against
padding. The first one in the guard already exceeds the seed's width. -/
theorem excludes (w : List Bool) : Guard.Excludes D [false,true] w := by
  intro a b _ le acc
  let v := Guard.block [false,true] 2 ++ b
  change scan D 0 w (a ++ Guard.block [false,true] 2 ++ b) = 1 at acc
  rw [scan_value,List.append_assoc,value_append] at acc
  have one : 1 ≤ value v := by
    change 1 ≤ value (false :: true :: true :: true :: false :: true :: b)
    rw [value,value]
    simp
    omega
  have lower := Nat.mul_le_mul_left (2^a.length) one
  rw [Nat.mul_one] at lower
  have lt := Nat.lt_of_lt_of_le (value_bound w) (Nat.pow_le_pow_right (by decide) le)
  change value a + 2^a.length * value v < value w + 0 at acc
  omega

theorem no_lower (x : Nat) (hx : 0 < x) :
    ∀ y, 0 < y → Guard.Padded [false,true] 2 (SmallMachineRegular.width x) (bits y) →
      ¬ y < x :=
  Guard.no_lower D ok hx (excludes (bits x))

end SmallMachineRank.Low.Numeric
