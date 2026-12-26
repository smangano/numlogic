import SmallMachine1494Top

/-!
# The fastest pattern on 1494 and the first visits to high columns

On Q = SGG SGG SGGG SGGG SGGG, each S shrinks the width by two
and each G grows it by one. Since the bottom advances one position
per tick, the absolute top moves by -1 or +2 respectively. The only
time it sits below its previous maximum is immediately after an S.
-/

namespace SmallMachine1494Top
open SmallMachineSlow

def shrink (t : Nat) : Bool :=
  let r := t % 18
  r == 0 || r == 3 || r == 6 || r == 10 || r == 14

def Follows (x T : Nat) : Prop :=
  ∀ j < T, if shrink j then
    width (run 1494 x (j+1)) + 2 = width (run 1494 x j)
  else width (run 1494 x (j+1)) = width (run 1494 x j) + 1

/-- Relative to the greatest absolute top seen to date. -/
def lag (t : Nat) : Nat :=
  let r := t % 18
  if r == 1 || r == 4 || r == 7 || r == 11 || r == 15 then 1 else 0

private def phase (r : Nat) : Nat :=
  [0,0,1,3,3,4,6,6,7,9,11,11,12,14,16,16,17,19].getD r 0

/-- Number of fresh columns that Q has reached by time t. -/
def peak (t : Nat) : Nat := 21*(t/18) + phase (t%18)

@[simp] theorem peak_zero : peak 0 = 0 := rfl
@[simp] theorem lag_zero : lag 0 = 0 := rfl
theorem peak_two : peak 2 = 1 := rfl

theorem peak_period (J : Nat) : peak (18*J) = 21*J := by
  rw [peak, show 18*J/18 = J by omega, show 18*J%18 = 0 by omega]
  rfl

theorem lag_period (J : Nat) : lag (18*J) = 0 := by
  unfold lag
  rw [show 18*J%18 = 0 by omega]
  rfl

theorem peak_add (J t : Nat) : peak (18*J+t) = 21*J + peak t := by
  rw [peak, peak, show (18*J+t)/18 = J+t/18 by omega,
    show (18*J+t)%18 = t%18 by omega]
  omega

theorem peak_bound (t : Nat) : t ≤ peak t + 1 := by
  have h : ∀ r : Fin 18, r.val ≤ peak r.val + 1 := by decide +kernel
  have hh : t%18 ≤ peak (t%18) + 1 := h ⟨t%18, by omega⟩
  have e := peak_add (t/18) (t%18)
  rw [show 18*(t/18)+t%18 = t by omega] at e
  omega

private theorem recurrences (t : Nat) :
    if shrink t then lag t = 0 ∧ lag (t+1) = 1 ∧ peak (t+1) = peak t
    else lag t ≤ 1 ∧ lag (t+1) = 0 ∧ peak (t+1) + lag t = peak t + 2 := by
  have step : ∀ r : Fin 18, if shrink r.val then
      lag r.val = 0 ∧ lag (r.val+1) = 1 ∧ peak (r.val+1) = peak r.val
    else lag r.val ≤ 1 ∧ lag (r.val+1) = 0 ∧ peak (r.val+1) + lag r.val = peak r.val + 2 :=
    by decide +kernel
  have e := step ⟨t%18, by omega⟩
  have a := peak_add (t/18) (t%18)
  have b := peak_add (t/18) (t%18+1)
  rw [show 18*(t/18)+t%18 = t by omega] at a
  rw [show 18*(t/18)+(t%18+1) = t+1 by omega] at b
  change (if shrink (t%18) then lag (t%18) = 0 ∧ lag (t%18+1) = 1 ∧ peak (t%18+1) = peak (t%18)
    else lag (t%18) ≤ 1 ∧ lag (t%18+1) = 0 ∧ peak (t%18+1) + lag (t%18) = peak (t%18) + 2) at e
  rw [show shrink (t%18) = shrink t by simp [shrink],
    show lag (t%18) = lag t by simp [lag],
    show lag (t%18+1) = lag (t+1) by
      unfold lag
      rw [show (t%18+1)%18 = (t+1)%18 by omega]] at e
  split
  · rename_i h
    rw [if_pos h] at e
    omega
  · rename_i h
    rw [if_neg h] at e
    omega

theorem Follows.restrict {x t T : Nat} (h : Follows x T) (ht : t ≤ T) : Follows x t :=
  fun j hj => h j (by omega)

theorem endpoint {x T : Nat} (h : Follows x T) :
    width (run 1494 x T) + T + lag T = width x + peak T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    have e := ih (h.restrict (by omega))
    have f := h t (by omega)
    have r := recurrences t
    by_cases s : shrink t
    · rw [if_pos s] at f r
      omega
    · rw [if_neg s] at f r
      omega

theorem peak_mono {a b : Nat} (h : a ≤ b) : peak a ≤ peak b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rename_i t
    change peak a ≤ peak (t+1)
    have r := recurrences t
    split at r <;> omega

private theorem attained {x T : Nat} (h : Follows x T) :
    ∃ t ≤ T, width (run 1494 x t) + t = width x + peak T := by
  cases T with
  | zero => exact ⟨0, by omega, rfl⟩
  | succ t =>
    have r := recurrences t
    split at r
    · have e := endpoint (h.restrict (Nat.le_succ t))
      exact ⟨t, by omega, by omega⟩
    · have e := endpoint h
      exact ⟨t+1, by omega, by omega⟩

/-- First visits to columns and exact Q width changes give the same test.
If a row vanishes its width stays zero. This gives a rise of one in
absolute coordinates, incompatible with the prescribed next move. -/
theorem follows_iff (x T : Nat) :
    Follows x T ↔ ∀ t ≤ T, ∀ k : Nat,
      (∀ j ≤ t, width (run 1494 x j) + j ≤ width x + k) ↔ peak t ≤ k := by
  constructor
  · intro h t ht k
    constructor
    · intro bound
      obtain ⟨j,hj,e⟩ := attained (h.restrict ht)
      have := bound j hj
      omega
    · intro pk j hj
      have e := endpoint (h.restrict (Nat.le_trans hj ht))
      have := peak_mono hj
      omega
  induction T with
  | zero => intro _ j hj; omega
  | succ t ih =>
    intro h
    have prev := ih (fun i hi => h i (by omega))
    intro j hj
    by_cases hjt : j < t
    · exact prev j hjt
    have jt : j = t := by omega
    subst j
    have e := endpoint prev
    have r := recurrences t
    have cur := h (t+1) (Nat.le_refl _)
    have cap := (cur (peak (t+1))).mpr (Nat.le_refl _) (t+1) (Nat.le_refl _)
    split
    · rename_i s
      rw [if_pos s] at r
      by_cases z : run 1494 x t = 0
      · rw [run,z,zero,width_zero] at cap
        rw [z,width_zero] at e
        omega
      rw [run] at cap ⊢
      have := dichotomy z
      omega
    · rename_i s
      rw [if_neg s] at r
      have lt : width x + (peak (t+1)-1) < width (run 1494 x (t+1)) + (t+1) := by
        apply Nat.lt_of_not_ge
        intro upper
        have bad := (cur (peak (t+1)-1)).mp (by
          intro i hi
          by_cases hi' : i ≤ t
          · exact (h t (by omega) _).mpr (by omega) i hi'
          · rw [show i = t+1 by omega]
            exact upper)
        omega
      omega

end SmallMachine1494Top
