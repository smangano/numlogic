import DepthCore

/-!
# Comparing binary widths modulo a fixed number

Two opposite finite rankings distinguish any pair of unequal residues.
Each reader has three banks of m states. The first two count whole
blocks on either tape. In the last bank every step uses the first tape,
the first step uses it alone, and fewer than m steps are allowed.
-/

namespace SmallMachineRank.Depth
open SmallMachineRank.Heads SmallMachineRegular SmallMachineU.EnvelopeLower

/-- Order by the width residue, reversing the order when requested. -/
def widthOrder (m : ℕ) (rev : Bool) : Rel := fun x y =>
  if rev then width x % m < width y % m else width y % m < width x % m

namespace WidthReader
variable {m : ℕ} (hm : 0 < m)

private def left (i : ℕ) : Fin (3*m) :=
  ⟨i % m, by have := Nat.mod_lt i hm; omega⟩

private def right (i : ℕ) : Fin (3*m) :=
  if i % m = 0 then left hm 0
  else ⟨m + i % m, by have := Nat.mod_lt i hm; omega⟩

private def last (i : ℕ) (hi : i < m) : Fin (3*m) :=
  ⟨2*m+i, by omega⟩

/-- The two block counters share their zero state. A move out of that
state can instead commit to comparing the remaining short suffixes. -/
private inductive Move (hm : 0 < m) :
    Fin (3*m) → Option Bool → Option Bool → Fin (3*m) → Prop where
  | skipX (i : ℕ) (a : Bool) :
      Move hm (left hm i) (some a) none (left hm (i+1))
  | skipY (i : ℕ) (b : Bool) :
      Move hm (right hm i) none (some b) (right hm (i+1))
  | enter (a : Bool) (h : 1 < m) :
      Move hm (left hm 0) (some a) none (last 1 h)
  | more (i : ℕ) (a : Bool) (b : Option Bool) (h : i+1 < m) :
      Move hm (last i (by omega)) (some a) b (last (i+1) h)

private def reader (hm : 0 < m) : Reader (3*m) where
  init := left hm 0
  final s := 2*m ≤ s.val
  move s a b _ t := Move hm s a b t

/-- What the lengths of the remaining input must satisfy at each state. -/
private def need (s : Fin (3*m)) (x y : ℕ) : Prop :=
  if s.val < m then y % m < (s.val + x) % m
  else if s.val < 2*m then (s.val - m + y) % m < x % m
  else y ≤ x ∧ s.val - 2*m + x < m

private theorem need_left (i x y : ℕ) :
    need (left hm i) x y ↔ y % m < (i+x) % m := by
  simp [need, left, Nat.mod_lt i hm, Nat.mod_add_mod]

private theorem need_right (i x y : ℕ) :
    need (right hm i) x y ↔ (i+y) % m < x % m := by
  unfold right
  split
  · next h =>
      rw [need_left, ← Nat.mod_add_mod i, h, Nat.zero_add, Nat.zero_add]
  · have hi := Nat.mod_lt i hm
    simp [need, show ¬m+i%m < m by omega, show m+i%m < 2*m by omega,
      Nat.mod_add_mod]

private theorem need_last (i x y : ℕ) (hi : i < m) :
    need (last i hi) x y ↔ y ≤ x ∧ i+x < m := by
  simp [need, last, show ¬2*m+i < m by omega, show ¬2*m+i < 2*m by omega]

private theorem sound {s t : Fin (3*m)} {x y : List Bool} {v : ℕ}
    (p : Path (reader hm) s x y v t) (done : (reader hm).final t) :
    need s x.length y.length := by
  induction p with
  | nil s =>
    change 2*m ≤ s.val at done
    have := s.isLt
    simp [need, show ¬s.val < m by omega, show ¬s.val < 2*m by omega]
    omega
  | @step s u t a b w x y v _ edge _ ih =>
    specialize ih done
    change Move hm s a b u at edge
    cases edge with
    | skipX =>
      rw [need_left] at ih ⊢
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih
    | skipY =>
      rw [need_right] at ih ⊢
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih
    | enter =>
      rw [need_last] at ih
      rw [need_left]
      simp only [Option.toList_none, List.nil_append, Option.toList_some,
        List.cons_append, List.length_cons, Nat.zero_add]
      rw [Nat.mod_eq_of_lt (show y.length < m by omega),
        Nat.mod_eq_of_lt (show x.length+1 < m by omega)]
      omega
    | more i a b h =>
      rw [need_last] at ih ⊢
      have : b.toList.length ≤ 1 := by cases b <;> simp
      simp only [List.length_append, Option.toList_some, List.length_cons, List.length_nil]
      omega

private theorem skipX (i : ℕ) (x : List Bool) :
    Path (reader hm) (left hm i) x [] 0 (left hm (i+x.length)) := by
  induction x generalizing i with
  | nil => exact .nil _
  | cons a x ih =>
    rw [List.length_cons, show i+(x.length+1) = i+1+x.length by omega]
    exact .step (a := some a) (b := none) (w := false) (Or.inl (by simp))
      (Move.skipX i a) (ih (i+1))

private theorem skipY (i : ℕ) (y : List Bool) :
    Path (reader hm) (right hm i) [] y 0 (right hm (i+y.length)) := by
  induction y generalizing i with
  | nil => exact .nil _
  | cons b y ih =>
    rw [List.length_cons, show i+(y.length+1) = i+1+y.length by omega]
    exact .step (a := none) (b := some b) (w := false) (Or.inr (by simp))
      (Move.skipY i b) (ih (i+1))

private theorem finish (x y : List Bool) (i : ℕ) (hi : i < m)
    (short : i+x.length < m) (le : y.length ≤ x.length) :
    ∃ t, (reader hm).final t ∧ Path (reader hm) (last i hi) x y 0 t := by
  induction x generalizing i y with
  | nil =>
    have : y = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero le)
    subst y
    exact ⟨last i hi, Nat.le_add_right (2*m) i, .nil _⟩
  | cons a x ih =>
    rw [List.length_cons] at short le
    have next : i+1 < m := by omega
    cases y with
    | nil =>
      obtain ⟨t,done,p⟩ := ih [] (i+1) next (by omega) (Nat.zero_le _)
      exact ⟨t,done,.step (a := some a) (b := none) (w := false)
        (Or.inl (by simp)) (Move.more i a none next) p⟩
    | cons b y =>
      obtain ⟨t,done,p⟩ := ih y (i+1) next (by omega) (Nat.le_of_succ_le_succ le)
      exact ⟨t,done,.step (a := some a) (b := some b) (w := false)
        (Or.inl (by simp)) (Move.more i a (some b) next) p⟩

private theorem tail (x y : List Bool) (short : x.length < m) (lt : y.length < x.length) :
    Accepts (reader hm) x y 0 := by
  cases x with
  | nil => exact False.elim (Nat.not_lt_zero _ lt)
  | cons a x =>
    rw [List.length_cons] at short lt
    have h : 1 < m := by omega
    obtain ⟨t,done,p⟩ := finish hm x y 1 h (by omega) (by omega)
    exact ⟨t,done,.step (a := some a) (b := none) (w := false)
      (Or.inl (by simp)) (Move.enter a h) p⟩

private theorem blocks (x : List Bool) :
    ∃ l r : List Bool, x = l ++ r ∧ l.length % m = 0 ∧ r.length = x.length % m := by
  let n := m * (x.length / m)
  have bound : n ≤ x.length := Nat.mul_div_le _ _
  refine ⟨x.take n,x.drop n,(List.take_append_drop ..).symm,?_,?_⟩
  · rw [List.length_take, min_eq_left bound, Nat.mul_mod_right]
  · rw [List.length_drop]
    have := Nat.mod_add_div x.length m
    unfold n
    omega

private theorem correct (x y : List Bool) :
    y.length % m < x.length % m ↔ ∃ v, Accepts (reader hm) x y v := by
  constructor
  · intro lt
    obtain ⟨a,b,hx,ha,hb⟩ := blocks (m := m) x
    obtain ⟨c,d,hy,hc,hd⟩ := blocks (m := m) y
    obtain ⟨t,done,p⟩ := tail hm b d (hb ▸ Nat.mod_lt _ hm) (by rwa [hb,hd])
    have px := skipX hm 0 a
    have py := skipY hm 0 c
    rw [Nat.zero_add, show left hm a.length = left hm 0 by
      apply Fin.ext; simp [left,ha]] at px
    rw [Nat.zero_add, show right hm c.length = left hm 0 by simp [right,hc],
      show right hm 0 = left hm 0 by simp [right]] at py
    rw [hx,hy]
    refine ⟨0,t,done,?_⟩
    simpa using! Heads.append (Heads.append px py) p
  · rintro ⟨v,t,done,p⟩
    have h := sound hm p done
    change need (left hm 0) _ _ at h
    rwa [need_left, Nat.zero_add] at h

private def flipTapes {q : ℕ} (D : Reader q) : Reader q :=
  {D with move := fun s a b w t => D.move s b a w t}

private theorem flipPath {q : ℕ} {D : Reader q} {s t : Fin q} {x y : List Bool} {v : ℕ}
    (p : Path D s x y v t) : Path (flipTapes D) s y x v t := by
  induction p with
  | nil => exact .nil _
  | step moves edge _ ih => exact .step moves.symm edge ih

private theorem flipAccepts {q : ℕ} {D : Reader q} {x y : List Bool} {v : ℕ} :
    Accepts (flipTapes D) x y v ↔ Accepts D y x v := by
  constructor <;> rintro ⟨t,done,p⟩ <;> exact ⟨t,done,flipPath p⟩

end WidthReader

open WidthReader

/-- Both orientations use the same state budget. -/
theorem widthOrder_makes {m : ℕ} (hm : 0 < m) (rev : Bool) :
    Makes (3*m) (widthOrder m rev) := by
  refine ⟨?_,?_,?_⟩
  · cases rev with
    | false =>
      refine ⟨reader hm, fun x y _ _ => ?_⟩
      simpa [widthOrder, bits_length] using correct hm (bits x) (bits y)
    | true =>
      refine ⟨flipTapes (reader hm), fun x y _ _ => ?_⟩
      simpa [widthOrder, bits_length, flipAccepts] using correct hm (bits y) (bits x)
  · let rank := fun x => if rev then m - width x % m else width x % m
    apply Subrelation.wf _ (InvImage.wf rank Nat.lt_wfRel.wf)
    intro y x h
    change rank y < rank x
    have hxy := h.2.2
    have := Nat.mod_lt (width y) hm
    cases rev <;> simp [rank,widthOrder] at * <;> omega
  · intro x y z _ _ _ h k
    cases rev <;> simp [widthOrder] at * <;> omega

theorem widthOrder_of_ne {x y m : ℕ} (h : width x % m ≠ width y % m) :
    ∃ rev, widthOrder m rev x y := by
  rcases lt_or_gt_of_ne h with lt | gt
  · exact ⟨true,lt⟩
  · exact ⟨false,gt⟩

/-- A nonzero width gap smaller than the modulus is always detected. -/
theorem widthOrder_covers {x y m : ℕ} (hxy : width x ≠ width y)
    (hx : width x < width y + m) (hy : width y < width x + m) :
    ∃ rev, widthOrder m rev x y := by
  apply widthOrder_of_ne
  intro h
  apply hxy
  apply Nat.ModEq.eq_of_abs_lt h
  rw [abs_lt]
  omega

end SmallMachineRank.Depth
