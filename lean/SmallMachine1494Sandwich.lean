import SmallMachine1494Stay

/-!
# Transfers in both directions for stays on Q

Claude's comparison of the longest stays in §7 of the column note,
with the time origin corrected in the 20:28 UTC review. We use finite
prefixes rather than maxima so that an infinite stay is allowed.
-/

namespace SmallMachine1494Stay
open SmallMachineSlow SmallMachineGrowth SmallMachine1494Psi SmallMachine1494Top
open SmallMachinePump (run_add)

/-- At time s ≥ n+1, the initial n supplied letters are exhausted.
A higher column sees the part of a real row above its moving cut. -/
theorem late_read (w : List State) (s k : Nat)
    (lo : w.length + 1 ≤ s) (hi : s ≤ w.length + k) :
    stack 1494 ((raws (0 :: w) k).take s) 0 =
      run 1494 (SmallMachine1494Psi.row w) (s - (w.length + 1)) / 2^(w.length + k - s) := by
  let d := s - (w.length + 1)
  let e := w.length + k - s
  have len : (raws (0 :: w) d).length = s := by
    rw [length_raws, List.length_cons]; unfold d; omega
  conv => lhs; rw [show k = d + (1+e) by unfold d e; omega, raws_add,
    stack_take_raws _ _ _ (Nat.le_of_eq len.symm), List.take_of_length_le (Nat.le_of_eq len),
    Nat.add_comm 1 e, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
  change SmallMachine1494Psi.row (raws (0 :: w) d) / 2^e = _
  rw [row_raws, show SmallMachine1494Psi.row (0 :: w) = SmallMachine1494Psi.row w by
    rw [SmallMachine1494Psi.row, stack, scan_zero]; rfl]

private theorem late_zero (w : List State) (p i k : Nat)
    (lo : w.length + 1 ≤ p) (hi : p+i ≤ w.length + k) :
    stack 1494 ((raws (0 :: w) k).take (p+i)) 0 = 0 ↔
      width (run 1494 (run 1494 (SmallMachine1494Psi.row w) (p-(w.length+1))) i) + (p+i)
        ≤ w.length + k := by
  rw [late_read w _ k (by omega) hi,
    show p+i-(w.length+1) = p-(w.length+1)+i by omega, run_add,
    Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _), ← width_le_iff]
  omega

/-- At a period boundary strictly after the last supplied letter, the
row is real and has exactly the width prescribed by Q. -/
theorem restart {w : List State} {T J : Nat} (h : WordStay w T)
    (lo : w.length + 1 ≤ 18*J) (hi : 18*J ≤ T) :
    ∃ y, width y = w.length + 3*J ∧ Follows y (T - 18*J) := by
  let p := 18*J
  let y := run 1494 (SmallMachine1494Psi.row w) (p-(w.length+1))
  have hj : 1 ≤ J := by omega
  have before : peak (p-1) = 21*J-2 := by
    rw [show p-1 = 18*(J-1)+17 by unfold p; omega, peak_add,
      show peak 17 = 19 by rfl]
    omega
  have top : peak p = 21*J := peak_period J
  have prior (k : Nat) (hk : 21*J-1 ≤ k) : Clear w (p-1) k :=
    (h _ (by unfold p; omega) k).mpr (by omega)
  have at_p (k : Nat) (hk : 21*J-1 ≤ k) :
      width y + p ≤ w.length + k ↔ 21*J ≤ k := by
    have a := late_zero w p 0 k lo (by unfold p; omega)
    rw [Nat.add_zero, run] at a
    rw [← top, ← h p hi, show width y + p ≤ w.length + k ↔ _ from a.symm]
    exact ⟨fun e i he => by
      by_cases lt : i < p
      · exact prior k hk i (by omega)
      · rwa [show i = p by omega],
      fun e => e p (Nat.le_refl p)⟩
  have wy : width y = w.length + 3*J := by
    have cap := (at_p (21*J) (by omega)).mpr (Nat.le_refl _)
    have lower := mt (at_p (21*J-1) (by omega)).mp (by omega)
    unfold p at cap lower
    omega
  refine ⟨y, wy, (follows_iff y _).mpr ?_⟩
  intro t ht k
  by_cases room : p+t ≤ w.length + (21*J+k)
  · have test := h (p+t) (by unfold p; omega) (21*J+k)
    rw [peak_add, Nat.add_le_add_iff_left] at test
    rw [← test]
    constructor
    · intro bound j hj'
      by_cases early : j < p
      · exact prior _ (by omega) j (by omega)
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
      apply (late_zero w p i _ lo (by omega)).mpr
      have b := bound i (by omega)
      change width (run 1494 y i) + (p+i) ≤ _
      unfold p at room ⊢
      omega
    · intro clear i he
      have a := (late_zero w p i (21*J+k) lo (by omega)).mp (clear _ (by omega))
      change width (run 1494 y i) + (p+i) ≤ _ at a
      unfold p at a
      omega
  · have := peak_bound t
    unfold p at room
    exact iff_of_false (fun e => by have := e t (Nat.le_refl _); omega) (by omega)

/-- Finite form of the upper bound. In fact we can specify the exact
width of the real row and we do not need a gap assumption on w. -/
theorem upper {w : List State} {T : Nat} (h : WordStay w T) :
    T ≤ w.length + 18 ∨
    ∃ y, width y = w.length + 3*(w.length/18+1) ∧
      width y ≤ 7*w.length/6 + 3 ∧ Follows y (T-(w.length+18)) := by
  by_cases short : T ≤ w.length+18
  · exact Or.inl short
  obtain ⟨y,eq,stay⟩ := restart (J := w.length/18+1) h (by omega) (by omega)
  exact Or.inr ⟨y, eq, by omega, stay.restrict (by omega)⟩

/-- Any bound for the indicated range of real widths gives an upper
bound on the duration for words. No maximum need be attained. -/
theorem upper_bound {w : List State} {T B : Nat} (h : WordStay w T)
    (bound : ∀ x s, width x ≤ 7*w.length/6 + 3 → Follows x s → s ≤ B) :
    T ≤ w.length + 18 + B := by
  rcases upper h with short|⟨y,_,le,stay⟩
  · omega
  · have := bound y _ le stay
    omega

def LinearRows : Prop :=
  ∃ C : Nat, ∀ x T : Nat, Follows x T → T ≤ C * width x

def LinearWords : Prop :=
  ∃ C : Nat, ∀ (w : List State) (T : Nat), Rule w → WordStay w T → T ≤ C * w.length

/-- The two linear laws are equivalent. The constants may differ.
This proves neither law by itself. -/
theorem linear_iff : LinearRows ↔ LinearWords := by
  constructor
  · rintro ⟨C,bound⟩
    refine ⟨19 + C*4, ?_⟩
    intro w T rule h
    have hn : 0 < w.length := by
      cases w with
      | nil => cases rule.1 <;> contradiction
      | cons a w => simp
    rw [Nat.add_mul, Nat.mul_assoc C]
    rcases upper h with short|⟨y,eq,_,stay⟩
    · omega
    · have le := Nat.le_trans (bound y _ stay)
        (Nat.mul_le_mul_left C (show width y ≤ 4*w.length by omega))
      omega
  · rintro ⟨C,bound⟩
    refine ⟨C, ?_⟩
    intro x T h
    by_cases z : T = 0
    · omega
    have pos : 0 < width x := by
      have e := h 0 (by omega)
      change width (run 1494 x 1) + 2 = width x at e
      omega
    obtain ⟨w,eq,rule,stay⟩ := lower pos h
    rw [← eq]
    exact bound w T rule stay

end SmallMachine1494Stay
