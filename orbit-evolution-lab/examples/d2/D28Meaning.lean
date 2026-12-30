import D28Clocks

/-! Post-run interpretation. The search and the all-input checks of the
clock law have no dependency on this file or the reference formulas. -/

namespace D28Meaning
open OELClock

def zeros (x : Nat) : Nat :=
  if x = 0 then 0 else if x%2 = 1 then 0 else zeros (x/2) + 1
termination_by x
decreasing_by omega

section Parity
open Clock315Positive

private theorem locked (x a : Nat) (ha : a = 2 ∨ a = 3) : read reader a x = a := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x = 0
    · subst x; rw [OELClock.read, if_pos rfl]
    have stay : advance reader a (x%2) = a := by
      rcases show x%2 = 0 ∨ x%2 = 1 by omega with h|h <;>
        rw [h] <;> rcases ha with rfl|rfl <;> decide
    rw [read_step _ _ _ (by omega), stay, ih (x/2) (by omega)]

private theorem seek (x : Nat) (hx : 0 < x) (a : Nat) (ha : a ≤ 1) :
    reader.labels.getD (read reader a x) 0 = (zeros x + a) % 2 := by
  induction x using Nat.strongRecOn generalizing a with
  | ind x ih =>
    rw [read_step _ _ _ hx, zeros, if_neg (by omega)]
    by_cases hb : x%2 = 1
    · rw [if_pos hb, hb, locked]
      · rcases show a = 0 ∨ a = 1 by omega with rfl|rfl <;> decide
      · rcases show a = 0 ∨ a = 1 by omega with rfl|rfl <;> decide
    · have step : advance reader a 0 = 1-a := by
        rcases show a = 0 ∨ a = 1 by omega with rfl|rfl <;> decide
      rw [if_neg hb, show x%2 = 0 by omega, step, ih (x/2) (by omega) (by omega) _ (by omega)]
      omega

theorem parity (x : Nat) : label reader x = zeros x % 2 := by
  by_cases hx : x = 0
  · subst x; decide +kernel
  exact seek x (by omega) 0 (by decide)

end Parity

/-- The reader tracks an offset plus length modulo three. Only after a
one must its reported label match the length, because high zeros are
not legal endpoints. The empty word is checked separately. -/
def Tracks (r : Reader) (v : List Nat) : Prop :=
  0 < v.length ∧ ∀ a ∈ List.range v.length, ∀ b ∈ [0,1],
    let t := advance r a b
    t < v.length ∧ v.getD t 0 = (v.getD a 0 + 1)%3 ∧
      (b = 1 → r.labels.getD t 0 = v.getD t 0)

instance (r : Reader) (v : List Nat) : Decidable (Tracks r v) := by
  unfold Tracks; infer_instance

private theorem count {r : Reader} {v : List Nat} (h : Tracks r v)
    (x : Nat) (hx : 0 < x) (a : Nat) (ha : a < v.length) :
    r.labels.getD (read r a x) 0 = (v.getD a 0 + (x.log2 + 1)) % 3 := by
  induction x using Nat.strongRecOn generalizing a with
  | ind x ih =>
    obtain ⟨mem,step,last⟩ := h.2 a (List.mem_range.mpr ha) (x%2) (by simp; omega)
    rw [read_step _ _ _ hx]
    by_cases small : x = 1
    · subst x
      rw [show 1/2 = 0 by decide, OELClock.read, if_pos rfl, last rfl, step]
      rfl
    · rw [ih (x/2) (by omega) (by omega) _ mem, step, Nat.log2_def x, if_pos (by omega)]
      omega

def width (x : Nat) : Nat := if x = 0 then 0 else x.log2 + 1

theorem width1494 (x : Nat) : label Clock1494Positive.reader x = width x % 3 := by
  by_cases hx : x = 0
  · subst x; decide +kernel
  have h : Tracks Clock1494Positive.reader [0,1,2] := by decide +kernel
  rw [label, count h x (by omega) 0 h.1, width, if_neg hx]
  simp

theorem width18015 (x : Nat) : label Clock18015Positive.reader x =
    if x = 0 then 0 else (width x + 1)%3 := by
  by_cases hx : x = 0
  · subst x; decide +kernel
  have h : Tracks Clock18015Positive.reader [1,2,0,1] := by decide +kernel
  rw [label, count h x (by omega) 0 h.1, width, if_neg hx, if_neg hx]
  change (1 + (x.log2 + 1)) % 3 = (x.log2 + 1 + 1) % 3
  rw [Nat.add_comm 1]

theorem same_readers :
    Clock315Moving.reader = Clock315Positive.reader ∧
    Clock1494Moving.reader = Clock1494Positive.reader ∧
    Clock18015Moving.reader = Clock18015Positive.reader := ⟨rfl,rfl,rfl⟩

end D28Meaning
