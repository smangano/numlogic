import OELPrice

/-! Check reweighting on canonical words. A nonempty high suffix can always
end immediately with 1. This determines the required price offset at each
pair of states, even if the empty suffix would require a different offset. -/
namespace OELPrice

def offset (l r : Reader) (a b : Nat) : Int :=
  (price l a 1 : Int) - price r b 1

def Matching (l r : Reader) (pairs : List (Nat × Nat)) : Prop :=
  (0,0) ∈ pairs ∧ price l 0 0 = price r 0 0 ∧ offset l r 0 0 = 0 ∧
  ∀ p ∈ pairs, ∀ d ∈ [0,1],
    (advance l p.1 d, advance r p.2 d) ∈ pairs ∧
    (pay l p.1 d : Int) - pay r p.2 d +
      offset l r (advance l p.1 d) (advance r p.2 d) = offset l r p.1 p.2

instance (l r : Reader) (ps : List (Nat × Nat)) : Decidable (Matching l r ps) := by
  unfold Matching
  infer_instance

theorem Matching.equal {l r : Reader} {ps : List (Nat × Nat)}
    (h : Matching l r ps) (x : Nat) : price l 0 x = price r 0 x := by
  obtain ⟨root, empty, init, edges⟩ := h
  by_cases hx : x = 0
  · subst x; exact empty
  have suffix (y : Nat) (hy : 0 < y) (a b : Nat) (hab : (a,b) ∈ ps) :
      (price l a y : Int) - price r b y = offset l r a b := by
    induction y using Nat.strongRecOn generalizing a b with
    | ind y ih =>
      by_cases he : y = 1
      · subst y; rfl
      obtain ⟨mem, step⟩ := edges (a,b) hab (y%2) (by simp; omega)
      have tail := ih (y/2) (by omega) (by omega) _ _ mem
      rw [price_step l a y hy, price_step r b y hy]
      simp only at tail step
      omega
  have start := suffix x (by omega) 0 0 root
  omega

/-! Post-run verification of Claude's phase explanation for scanner 315.
On positive inputs the sign is +1 for an even number of trailing zeros,
-1 for an odd number. Zero receives the separate sign 0. -/

open SmallMachineSlow

def phase (x : Nat) : Int :=
  if x = 0 then 0 else if x%2 = 1 then 1 else -phase (x/2)
termination_by x
decreasing_by omega

theorem phase_double (x : Nat) : phase (2*x) = -phase x := by
  by_cases hx : x = 0
  · subst x; simp [phase]
  rw [phase, if_neg (by omega), if_neg (by omega), show 2*x/2 = x by omega]

theorem phase_odd (x : Nat) : phase (1+2*x) = 1 := by
  rw [phase, if_neg (by omega), if_pos (by omega)]

private theorem scan_signs (x : Nat) :
    phase (scan 315 0 x) = 1 ∧ phase (scan 315 1 x) = phase x ∧
    phase (scan 315 2 x) = -1 := by
  have hf : Flushes 315 := by decide
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x = 0
    · subst x; decide +kernel
    obtain ⟨h0,h1,h2⟩ := ih (x/2) (by omega)
    rw [scan_step hf 0, scan_step hf 1, scan_step hf 2]
    rcases show low x = 0 ∨ low x = 1 from (by unfold low; simp [Fin.ext_iff]; omega) with hb|hb
    · rw [hb]
      change phase (1+2*scan 315 1 (x/2)) = 1 ∧
        phase (0+2*scan 315 1 (x/2)) = phase x ∧ phase (0+2*scan 315 0 (x/2)) = -1
      have hx0 : x%2 = 0 := congrArg Fin.val hb
      rw [phase_odd, Nat.zero_add, Nat.zero_add, phase_double, phase_double, h0, h1,
        ← phase_double, show 2*(x/2) = x by omega]
      exact ⟨rfl,rfl,rfl⟩
    · rw [hb]
      change phase (0+2*scan 315 2 (x/2)) = 1 ∧
        phase (1+2*scan 315 0 (x/2)) = phase x ∧ phase (0+2*scan 315 0 (x/2)) = -1
      have hx1 : x%2 = 1 := congrArg Fin.val hb
      have px : phase x = 1 := by rw [phase, if_neg hx, if_pos hx1]
      rw [Nat.zero_add, Nat.zero_add, phase_double, phase_double, phase_odd, h2, h0, px]
      decide

theorem phase_flip (x : Nat) : phase (tick 315 x) = -phase x := by
  rw [tick_step (show Flushes 315 by decide)]
  rcases show low x = 0 ∨ low x = 1 from (by unfold low; simp [Fin.ext_iff]; omega) with hb|hb
  · have hx0 : x%2 = 0 := congrArg Fin.val hb
    rw [hb]
    change phase (scan 315 1 (x/2)) = -phase x
    rw [(scan_signs _).2.1]
    have := phase_double (x/2)
    rw [show 2*(x/2) = x by omega] at this
    omega
  · have hx1 : x%2 = 1 := congrArg Fin.val hb
    rw [hb]
    change phase (scan 315 2 (x/2)) = -phase x
    rw [(scan_signs _).2.2, phase, if_neg (by omega), if_pos hx1]

/-- Each pair carries an affine formula for the difference on a positive
suffix. Reading a zero negates its slope. Reading a one fixes the phase. -/
structure PhaseRow where
  left : Nat
  right : Nat
  slope : Int
  base : Int
  deriving DecidableEq

def PhaseMatch (l r : Reader) (ps : List PhaseRow) : Prop :=
  (⟨0,0,2,0⟩ : PhaseRow) ∈ ps ∧ price l 0 0 = price r 0 0 ∧
  ∀ p ∈ ps, (price l p.left 1 : Int) - price r p.right 1 = p.base + p.slope ∧
    ∀ d ∈ [0,1], ∃ q ∈ ps,
      q.left = advance l p.left d ∧ q.right = advance r p.right d ∧
      q.slope = (if d = 0 then -p.slope else 0) ∧
      (pay l p.left d : Int) - pay r p.right d + q.base =
        p.base + (if d = 0 then 0 else p.slope)

instance (l r : Reader) (ps : List PhaseRow) : Decidable (PhaseMatch l r ps) := by
  unfold PhaseMatch; infer_instance

theorem PhaseMatch.difference {l r : Reader} {ps : List PhaseRow}
    (h : PhaseMatch l r ps) (x : Nat) :
    (price l 0 x : Int) - price r 0 x = 2 * phase x := by
  obtain ⟨root, empty, edges⟩ := h
  by_cases hx : x = 0
  · subst x; rw [empty]; simp [phase]
  have suffix (y : Nat) (hy : 0 < y) (p : PhaseRow) (hp : p ∈ ps) :
      (price l p.left y : Int) - price r p.right y = p.base + p.slope * phase y := by
    induction y using Nat.strongRecOn generalizing p with
    | ind y ih =>
      obtain ⟨base,step⟩ := edges p hp
      by_cases he : y = 1
      · subst y; rw [base, show phase 1 = 1 by decide +kernel, Int.mul_one]
      obtain ⟨q,hq,hl,hr,hs,hb⟩ := step (y%2) (by simp; omega)
      have tail := ih (y/2) (by omega) (by omega) q hq
      rw [hl,hr,hs] at tail
      rw [price_step l p.left y hy, price_step r p.right y hy, phase, if_neg (by omega)]
      by_cases hd : y%2 = 0
      · rw [if_pos hd, Int.neg_mul] at tail
        rw [if_pos hd] at hb
        rw [if_neg (by omega), Int.mul_neg]
        omega
      · rw [if_neg hd, Int.zero_mul] at tail
        rw [if_neg hd] at hb
        rw [if_pos (by omega), Int.mul_one]
        omega
  simpa using suffix x (by omega) _ root

theorem phase_nonzero (x : Nat) (hx : 0 < x) : phase x ≠ 0 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [phase, if_neg (by omega)]
    split
    · decide
    · have := ih (x/2) (by omega) (by omega)
      omega

/-- A consequence already implied by the complete classification of 315,
here checked from the scanner alone. -/
theorem even_return (x n : Nat) (hx : 0 < x) (h : run 315 x n = x) : n%2 = 0 := by
  have alt (t : Nat) :
      phase (run 315 x t) = if t%2 = 0 then phase x else -phase x := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [run, phase_flip, ih]
      split <;> split <;> omega
  have a := alt n
  rw [h] at a
  by_cases odd : n%2 = 0
  · exact odd
  rw [if_neg odd] at a
  have := phase_nonzero x hx
  omega

end OELPrice
