import SmallMachine321Runs
import SmallMachine321Digits
import SmallMachinePump

/-!
# Entry time and all cycles of machine 321

Use the longest zero run until no two adjacent bits are zero. One
more tick puts the orbit into the base-four digit set. A periodic
input returns after arbitrarily many ticks, so it belongs to that set.
-/

namespace SmallMachine321
open SmallMachineSlow SmallMachineRegular SmallMachinePump

/-- The input pairs are 01, 10 or 11. An unpaired high 1 uses the 01 rule. -/
theorem enters (x : Nat) (hx : longest x ≤ 1) : Digits (tick 321 x) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hz : x = 0
    · rw [hz, arithmetic.1]; exact .zero
    let u := x/4
    have high := ih u (by omega) (Nat.le_trans (drop_pair x) hx)
    have bad : x ≠ 4*u := by
      intro h
      have := double_zero u (by omega)
      rw [h] at hx
      omega
    obtain ⟨_,one,two,three⟩ := arithmetic.2 u
    rcases (show x = 4*u+1 ∨ x = 4*u+2 ∨ x = 4*u+3 by omega) with h | h | h
    · rw [h, one]; exact .two high
    · rw [h, two]; exact .three high
    · rw [h, three]; exact .two high

/-- A bound on the first visit to the periodic set. Zero starts there. -/
def deadline (x : Nat) : Nat := if x = 0 then 0 else max (longest x) 1

theorem deadline_width (x : Nat) : deadline x ≤ width x := by
  by_cases hz : x = 0
  · subst x; decide +kernel
  rw [deadline, if_neg hz]
  have := longest_width x
  have := (width_pos (x := x)).mpr (by omega)
  omega

theorem runs_bound (x t : Nat) :
    longest (run 321 x t) ≤ max (longest x - t) 1 := by
  induction t with
  | zero => rw [run, Nat.sub_zero]; exact Nat.le_max_left ..
  | succ t ih =>
    rw [run]
    have := contraction (run 321 x t)
    omega

theorem reaches (x t : Nat) (ht : deadline x ≤ t) : Digits (run 321 x t) := by
  have bound : longest x ≤ deadline x := by
    by_cases hz : x = 0
    · subst x; decide +kernel
    rw [deadline, if_neg hz]
    exact Nat.le_max_left ..
  cases t with
  | zero =>
    unfold deadline at ht
    split at ht
    · subst x; exact .zero
    · omega
  | succ t =>
    rw [run]
    apply enters
    have := runs_bound x t
    omega

/-- A uniform bound for all seeds that fit in n bits, including n = 0. -/
theorem reaches_by_width (x n t : Nat) (hx : x < 2^n) (ht : n ≤ t) :
    Digits (run 321 x t) := by
  apply reaches
  suffices width x ≤ n from Nat.le_trans (deadline_width x) (Nat.le_trans this ht)
  clear ht
  induction n generalizing x with
  | zero =>
    rw [Nat.pow_zero] at hx
    rw [show x = 0 by omega]; decide +kernel
  | succ n ih =>
    rw [Nat.pow_succ] at hx
    have := ih (x/2) (by omega)
    rw [width]
    split <;> omega

theorem settles (x t : Nat) (ht : deadline x ≤ t) :
    run 321 x (t+2) = run 321 x t :=
  (reaches x t ht).twice

theorem periodic_iff (x : Nat) :
    (∃ p, 0 < p ∧ run 321 x p = x) ↔ Digits x := by
  constructor
  · rintro ⟨p,hp,ret⟩
    have repeat_at (n : Nat) : run 321 x (n*p) = x := by
      induction n with
      | zero => rw [Nat.zero_mul, run]
      | succ n ih => rw [Nat.succ_mul, run_add, ih, ret]
    have mem := reaches x _ (Nat.le_mul_of_pos_right (deadline x) hp)
    rw [repeat_at] at mem
    exact mem
  · exact fun hx => ⟨2, by decide, hx.twice⟩

theorem fixed_iff (x : Nat) : tick 321 x = x ↔ x = 0 := by
  constructor
  · intro h
    have mem := (periodic_iff x).mp ⟨1, by decide, h⟩
    by_cases hz : x = 0
    · exact hz
    · exact (mem.ne (by omega) h).elim
  · rintro rfl; exact arithmetic.1

theorem period_two_iff (x : Nat) :
    (run 321 x 2 = x ∧ tick 321 x ≠ x) ↔ 0 < x ∧ Digits x := by
  constructor
  · rintro ⟨ret,ne⟩
    rw [Ne, fixed_iff] at ne
    exact ⟨by omega, (periodic_iff x).mp ⟨2, by decide, ret⟩⟩
  · rintro ⟨hx,mem⟩
    exact ⟨mem.twice, mem.ne hx⟩

/-- In particular positive orbits have least period two by the deadline. -/
theorem positive_tail (x t : Nat) (hx : 0 < x) (ht : deadline x ≤ t) :
    run 321 x (t+2) = run 321 x t ∧ run 321 x (t+1) ≠ run 321 x t := by
  have pos (i : Nat) : 0 < run 321 x i := by
    induction i with
    | zero => exact hx
    | succ i ih => exact positive _ ih
  exact ⟨settles x t ht, (reaches x t ht).ne (pos t)⟩

/-- The classification and time bound using just the arithmetic equations. -/
theorem recurrence_classification {f a : Nat → Nat} (hf : Equations f)
    (ha : ∀ t, a (t+1) = f (a t)) :
    (∀ x, f x = x ↔ x = 0) ∧
    ((∃ p, 0 < p ∧ a p = a 0) ↔ Digits (a 0)) ∧
    ∀ t, deadline (a 0) ≤ t →
      Digits (a t) ∧ a (t+2) = a t ∧ (0 < a 0 → a (t+1) ≠ a t) := by
  have agrees (t : Nat) : a t = run 321 (a 0) t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [ha, unique hf, ih, run]
  refine ⟨by rw [unique hf]; exact fixed_iff, ?_, ?_⟩
  · rw [← periodic_iff]
    exact exists_congr fun p => by rw [agrees p]
  · intro t ht
    rw [agrees t, agrees (t+2), agrees (t+1)]
    exact ⟨reaches _ _ ht, settles _ _ ht, fun hx => (positive_tail _ _ hx ht).2⟩

/-- This input takes all four ticks. None of the earlier values is periodic. -/
theorem example16 :
    (List.range 7).map (run 321 16) = [16,24,44,86,171,254,171] ∧
    deadline 16 = 4 ∧ ∀ t ∈ List.range 4, run 321 16 (t+2) ≠ run 321 16 t := by
  decide +kernel

end SmallMachine321
