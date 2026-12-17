import DepthCore

/-!
# Strict comparisons within a binary width

Both heads advance together. The highest unequal column read so far
determines the comparison, so each unequal column replaces the state.
-/

namespace SmallMachineRank.Depth
open SmallMachineRegular SmallMachineU.EnvelopeLower SmallMachineRank.Heads

/-- The two numerical orders restricted to words of equal length. -/
def same (b : Bool) (x y : ℕ) : Prop :=
  width x = width y ∧ (if b then x < y else y < x)

private def value : List Bool → ℕ
  | [] => 0
  | a :: x => 2 * value x + a.toNat

private theorem value_bits (x : ℕ) : value (bits x) = x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases zero : x = 0
    · subst x
      decide +kernel
    have shape : bits x = x.testBit 0 :: bits (x/2) := by
      unfold bits
      rw [width, ite_eq_right zero, List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext i
      exact Nat.testBit_succ _ _
    rw [shape, value, ih _ (by omega), Nat.testBit_zero]
    by_cases h : x % 2 = 1 <;> simp [h] <;> omega

private def update (s : Fin 3) (x y : ℕ) : Fin 3 :=
  if x < y then 1 else if y < x then 2 else s

private def reader (b : Bool) : Reader 3 where
  init := 0
  final t := t = if b then 1 else 2
  move s i j w u := ∃ a c : Bool, i = some a ∧ j = some c ∧ w = false ∧
    u = update s a.toNat c.toNat

private theorem column (s : Fin 3) (a c : Bool) (x y : ℕ) :
    update (update s a.toNat c.toNat) x y = update s (2*x+a.toNat) (2*y+c.toNat) := by
  cases a <;> cases c <;> simp [update] <;> split_ifs <;> omega

private theorem result {b : Bool} {s t : Fin 3} {x y : List Bool} {v : ℕ}
    (p : Path (reader b) s x y v t) :
    x.length = y.length ∧ t = update s (value x) (value y) := by
  induction p with
  | nil => exact ⟨rfl, rfl⟩
  | step _ edge _ ih =>
    obtain ⟨a,c,rfl,rfl,rfl,rfl⟩ := edge
    exact ⟨congrArg Nat.succ ih.1, ih.2.trans (column ..)⟩

private theorem run (b : Bool) (s : Fin 3) (x y : List Bool) (h : x.length = y.length) :
    Path (reader b) s x y 0 (update s (value x) (value y)) := by
  induction x generalizing s y with
  | nil =>
    have := List.length_eq_zero_iff.mp h.symm
    subst y
    exact .nil _
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons c y =>
      rw [value, value, ← column]
      exact Path.step (D := reader b) (s := s) (u := update s a.toNat c.toNat)
        (a := some a) (b := some c) (w := false) (Or.inl (by simp))
        ⟨a,c,rfl,rfl,rfl,rfl⟩ (ih _ y (Nat.succ.inj h))

private theorem presents (b : Bool) : Tail.Presents (reader b) (same b) := by
  intro x y _ _
  have done : (reader b).final (update 0 x y) ↔ (if b then x < y else y < x) := by
    cases b <;> simp [reader, update] <;> split_ifs <;> omega
  constructor
  · rintro ⟨eq,lt⟩
    have p := run b 0 (bits x) (bits y) (by rw [bits_length, bits_length, eq])
    rw [value_bits, value_bits] at p
    exact ⟨0,_,done.mpr lt,p⟩
  · rintro ⟨v,t,final,p⟩
    obtain ⟨eq,h⟩ := result p
    rw [bits_length, bits_length] at eq
    rw [value_bits, value_bits] at h
    exact ⟨eq,done.mp (h ▸ final)⟩

/-- Increasing values have decreasing distance to the next power of two
as long as the width stays fixed. -/
private theorem wf (b : Bool) : WellFounded (Edge (same b)) := by
  cases b
  · exact Subrelation.wf (fun h => h.2.2.2) Nat.lt_wfRel.wf
  · apply Subrelation.wf _ (InvImage.wf (fun x => 2^width x - x) Nat.lt_wfRel.wf)
    rintro y x ⟨hx,_,eq,lt⟩
    change 2^width y - y < 2^width x - x
    rw [← eq]
    change x < y at lt
    have w := width_pos.mpr hx
    have bound : x < 2^width x := Nat.lt_pow_two_of_testBit x fun i hi =>
      (SmallMachineU.top x (width x - 1) (by omega)).2 i (by omega)
    omega

theorem same_makes (b : Bool) : Makes 3 (same b) := by
  refine ⟨⟨reader b, presents b⟩, wf b, ?_⟩
  rintro x y z _ _ _ ⟨xy,lt⟩ ⟨yz,gt⟩
  refine ⟨xy.trans yz, ?_⟩
  cases b <;> simp at * <;> omega

end SmallMachineRank.Depth
