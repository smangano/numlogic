import OELGroupingExclusions

/-!
# Composing exclusions with a minimum starting width

The last-crossing argument of section 6, Theorem 3 of notes/1494-speed.md,
for the signed-move checker. Only the start of each excluded word is
restricted. No hypothesis is made about widths inside that word.
-/

namespace OELGrouping.Exclusions
open SmallMachineSlow (tick run)
open SmallMachineRegular (width)

def AlphabetFrom (c W : Nat) (A : Word) : Prop :=
  ∀ x, W ≤ width x → gain c x ∈ A

def AvoidsFrom (c W : Nat) (F : List Word) : Prop :=
  ∀ w ∈ F, ∀ x t, W ≤ width x → trace c x t ≠ w

variable {c U V W : Nat} {A : Word} {F G : List Word} {a b d : Int} {p : Vertex F → Int}

theorem Avoids.fromWidth (h : Avoids c F) (W : Nat) : AvoidsFrom c W F :=
  fun w hw x t _ => h w hw x t

theorem AvoidsFrom.raise (h : AvoidsFrom c U F) (hu : U ≤ W) : AvoidsFrom c W F :=
  fun w hw x t hx => h w hw x t (Nat.le_trans hu hx)

theorem AvoidsFrom.append (h : AvoidsFrom c U F) (k : AvoidsFrom c V G) :
    AvoidsFrom c (max U V) (F ++ G) := by
  intro w hw
  exact (List.mem_append.mp hw).elim ((h.raise (Nat.le_max_left ..)) w)
    ((k.raise (Nat.le_max_right ..)) w)

/-- The final segment lies above the threshold at each move's source.
Starting below the threshold, a single step must not overshoot it.
On machines gaining at most one bit this premise is automatic. -/
theorem lastSegment (crossing : ∀ x, width x < W → width (tick c x) ≤ W) (x t : Nat) :
    ∃ y s, s ≤ t ∧ run c y s = run c x t ∧ width y ≤ max (width x) W ∧
      ∀ k, k < s → W ≤ width (run c y k) := by
  induction t with
  | zero => exact ⟨x, 0, Nat.le_refl _, rfl, Nat.le_max_left .., by simp⟩
  | succ t ih =>
    by_cases low : width (run c x t) < W
    · exact ⟨tick c (run c x t), 0, Nat.zero_le _, rfl,
        Nat.le_trans (crossing _ low) (Nat.le_max_right ..), by simp⟩
    obtain ⟨y,s,hs,eq,start,high⟩ := ih
    refine ⟨y,s+1,Nat.succ_le_succ hs,congrArg (tick c) eq,start,?_⟩
    intro k hk
    by_cases lt : k < s
    · exact high k lt
    rw [show k = s by omega, eq]
    omega

/-- For a nonnegative certified rate, replacing the initial width by
its maximum with W pays for every excursion below W, once in total. -/
theorem Checked.boundFrom (h : Checked A F a b d p) (nonneg : 0 ≤ a)
    (crossing : ∀ x, width x < W → width (tick c x) ≤ W)
    (ha : AlphabetFrom c W A) (hf : AvoidsFrom c W F) (x t : Nat) :
    b * ((width (run c x t) : Int) - ↑(max (width x) W)) ≤ a * t + d := by
  obtain ⟨y,s,hs,eq,start,high⟩ := lastSegment crossing x t
  have path := walkOn (P := fun z => W ≤ width z) ha hf a b y s high
  have weight := h.potential.bound path
  have allowance := (h.2 (context F (trace c y s)) (List.mem_attach ..)).1
  rw [eq] at weight
  have time := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hs) nonneg
  have base := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr start) (Int.le_of_lt h.1)
  rw [Int.mul_sub] at weight ⊢
  omega

end OELGrouping.Exclusions
