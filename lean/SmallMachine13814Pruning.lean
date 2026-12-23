import SmallMachine13814Ranks
import SmallMachine13814Digits

/-! # Certifying both directions of phase-window pruning for 13814

Ranks 1..20 count down to an extension (rank zero). Among vertices
whose rank exceeds 20, each transition raises the rank up to 33.
At rank 33 the window agrees with an ending, which can still have
nonzero high bits above it.
-/

namespace SmallMachine13814.Sync
open SmallMachineSlow

private def Local (i : Phase) (r a b : Nat) : Prop :=
  (a = 0 → r%32 = V i ∨ r%32 = W i) ∧
  (0 < a → a ≤ 20 → b < a) ∧
  (20 < a → 20 < b → min 33 (a+1) ≤ b) ∧
  (33 ≤ a → r = 0 ∨ r = 1 ∨ r = L i)

private def Test (i : Phase) (x : Nat) : Prop :=
  Local i (x%4096) (label i (x%4096)) (label (i+1) (G i x%4096))

private def localOK (i : Phase) (r a b : Nat) : Bool :=
  if a == 0 then r%32 == V i || r%32 == W i
  else if a ≤ 20 then decide (b < a)
  else (decide (b ≤ 20) || decide (min 33 (a+1) ≤ b)) &&
    (decide (a < 33) || r == 0 || r == 1 || r == L i)

private def edgeOK (i : Phase) (w y : Nat) : Bool :=
  localOK i (w%4096) (label i (w%4096)) (label (i+1) (y/2%4096))

/-- Traverse all 13-bit inputs, evaluating all three raw scans from
the high end as in SmallMachine1611Table. Each leaf checks the six
possible phases. The branch lemma verifies the scanner recurrence. -/
private def check : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, w, a, b, _ =>
    edgeOK 0 w a && edgeOK 1 w b && edgeOK 2 w a &&
    edgeOK 3 w b && edgeOK 4 w b && edgeOK 5 w b
  | d+1, w, a, b, c =>
    check d (2*w) (2*b) (1+2*c) (2*c) &&
    check d (2*w+1) (2*c) (1+2*b) (1+2*a)

private theorem local_sound (i : Phase) (r a b : Nat)
    (h : localOK i r a b = true) : Local i r a b := by
  unfold localOK at h
  unfold Local
  split at h
  · simp only [beq_iff_eq, Bool.or_eq_true] at *
    exact ⟨fun _ => h, by omega, by omega, by omega⟩
  · split at h
    · simp only [beq_iff_eq, decide_eq_true_eq] at *
      exact ⟨by omega, by omega, by omega, by omega⟩
    · simp only [beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true] at *
      exact ⟨by omega, by omega, by omega, by omega⟩

private theorem edge_sound (i : Phase) (w : Nat)
    (h : edgeOK i w (scan 13814 (scanner i) w) = true) : Test i w := by
  rw [raw_G] at h
  unfold edgeOK at h
  have b : ∀ j : Phase, (scanner j).val < 2 := by decide
  have := b i
  rw [show ((scanner i).val + 2 * G i w) / 2 = G i w by omega] at h
  exact local_sound _ _ _ _ h

private def scans (w a b c : Nat) : Prop :=
  scan 13814 0 w = a ∧ scan 13814 1 w = b ∧ scan 13814 2 w = c

private theorem branch {w a b c : Nat} (h : scans w a b c) :
    scans (2*w) (2*b) (1+2*c) (2*c) ∧
    scans (2*w+1) (2*c) (1+2*b) (1+2*a) := by
  have l0 : low (2*w) = 0 := by apply Fin.ext; change 2*w%2 = 0; omega
  have l1 : low (2*w+1) = 1 := by apply Fin.ext; change (2*w+1)%2 = 1; omega
  rcases h with ⟨rfl,rfl,rfl⟩
  unfold scans
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals
    rw [scan_step flushes]
    simp only [l0,l1,show 2*w/2 = w by omega, show (2*w+1)/2 = w by omega]
    first | rfl | exact Nat.zero_add _

private theorem sound {d w a b c : Nat} (h : scans w a b c)
    (ok : check d w a b c = true) (x : Nat)
    (lo : w * 2^d ≤ x) (hi : x < (w+1) * 2^d) (i : Phase) : Test i x := by
  induction d generalizing w a b c with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one] at lo hi
    have eq : x = w := by omega
    subst x
    rcases h with ⟨rfl,rfl,rfl⟩
    simp only [check, Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := ok
    apply edge_sound
    have cases : ∀ j : Phase, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
    rcases cases i with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  | succ d ih =>
    rw [check, Bool.and_eq_true] at ok
    rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm w 2] at lo
    rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm (w+1) 2] at hi
    by_cases s : x < (2*w+1) * 2^d
    · exact ih (branch h).1 ok.1 lo s
    · exact ih (branch h).2 ok.2 (Nat.le_of_not_gt s)
        (by rwa [show 2*w+1+1 = 2*(w+1) by omega])

set_option maxHeartbeats 0 in
private theorem checkedTree : check 13 0 2 1 0 = true := by decide +kernel

def grade (p : Pair) : Nat := label p.1 (p.2%4096)

/-- The 13th bit selects an edge. Higher bits are irrelevant. -/
theorem label_step (p : Pair) :
    (grade p = 0 → Extension p) ∧
    (0 < grade p → grade p ≤ 20 →
      grade (step p) < grade p) ∧
    (20 < grade p → 20 < grade (step p) →
      min 33 (grade p+1) ≤ grade (step p)) ∧
    (33 ≤ grade p → Ending (win p)) := by
  obtain ⟨i,x⟩ := p
  have h := sound (by unfold scans; decide +kernel) checkedTree (x%8192)
    (by simp) (by change x%8192 < 8192; omega) i
  have e : G i (x%8192)%4096 = G i x%4096 := by
    apply run_low 12 1
    change (x%2^13 ^^^ q i)%2^13 = (x ^^^ q i)%2^13
    rw [Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, Nat.mod_mod]
  unfold Test Local at h
  rw [e, show x%8192%4096 = x%4096 by omega, show x%4096%32 = x%32 by omega] at h
  exact h

end SmallMachine13814.Sync
