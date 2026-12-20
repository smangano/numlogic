import SmallMachineFamilies
import SmallMachineCopyRaw

/-! # Bounded width tests for the 24 three-state representatives

This is the grid in Orbit Lab's proof-boundary audit. The two witnesses for
a table need not be the same input. No bound on input length occurs in W.
-/
namespace SmallMachineWidthAudit
open SmallMachineSlow SmallMachinePump SmallMachineRegular SmallMachineFamilies
open SmallMachineBound

def W (c j k b : Nat) : Prop :=
  ∀ x, width (run c x (j+k)) ≤ max (width (run c x j)) b

def Grid (c : Nat) : Prop :=
  ∃ j k b, j ≤ 3 ∧ 1 ≤ k ∧ k ≤ 4 ∧ b ≤ 6 ∧ W c j k b

variable {c j k b : Nat}

theorem fits (x : Nat) : x < 2 ^ width x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [width]
    split
    · subst x; decide
    · have := ih (x/2) (by omega)
      rw [Nat.pow_succ]
      omega

/-- The first j+k iterates supply an orbit-specific initial bound. -/
theorem W.bound (h : W c j k b) (hk : 0 < k) {x m : Nat}
    (hm : ∀ i < j+k, width (run c x i) ≤ m) (i : Nat) :
    width (run c x i) ≤ max m b := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases early : i < j+k
    · exact Nat.le_trans (hm i early) (Nat.le_max_left _ _)
    have step := h (run c x (i-(j+k)))
    rw [← run_add, ← run_add, show i-(j+k)+(j+k) = i by omega,
      show i-(j+k)+j = i-k by omega] at step
    have := ih (i-k) (by omega)
    omega

theorem W.cycles (h : W c j k b) (hf : Flushes c) (hk : 0 < k) : Cycles c := by
  refine ⟨hf, fun x => repeat_of_bounded ?_⟩
  obtain ⟨m,hm⟩ := finite_max (fun i => width (run c x i)) (j+k)
  exact ⟨2 ^ max m b, fun i =>
    Nat.le_trans (Nat.le_of_lt (fits _)) (Nat.pow_le_pow_right (by decide) (h.bound hk hm i))⟩

theorem W.later (h : W c j k b) {d f : Nat} (hj : j ≤ d) (hb : b ≤ f) :
    W c d k f := by
  intro x
  have step := h (run c x (d-j))
  rw [← run_add, ← run_add, ← Nat.add_assoc, Nat.sub_add_cancel hj] at step
  omega

theorem W.double (h : W c j k b) : W c j (k+k) b := by
  intro x
  have step := W.later h (Nat.le_add_right j k) (Nat.le_refl b) x
  rw [Nat.add_assoc] at step
  have := h x
  omega

/-- Claude's reduction of 112 tests to two. A single gap has to work
uniformly. A choice of gap depending on the input is a different test. -/
theorem grid_iff : Grid c ↔ W c 3 3 6 ∨ W c 3 4 6 := by
  constructor
  · rintro ⟨j,k,b,hj,lo,hi,hb,h⟩
    have fixed := h.later hj hb
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl
    · exact .inr fixed.double.double
    · exact .inr fixed.double
    · exact .inl fixed
    · exact .inr fixed
  · rintro (h|h)
    · exact ⟨3,3,6,by decide,by decide,by decide,by decide,h⟩
    · exact ⟨3,4,6,by decide,by decide,by decide,by decide,h⟩

/-- Code, start violating gap 3, start violating gap 4. -/
def witnesses : List (Nat × Nat × Nat) :=
  [(315,16,16), (321,16,16), (1494,32,3840), (9450,88,56),
   (10134,204,292), (13814,96,96), (13815,48,48), (13820,8,432),
   (14031,80,3840), (14247,400,32), (14252,400,240), (17169,1320,1320),
   (17262,8,16), (23649,8,12), (25902,8,8), (28350,8,8),
   (40338,16,96), (40374,432,432), (40554,16,16), (1611,36,56),
   (11286,80,72), (20358,8,8), (23643,48,72), (28724,80,112)]

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checked : witnesses.map Prod.fst = targets ∧
    ∀ p ∈ witnesses,
      max (width (run p.1 p.2.1 3)) 6 < width (run p.1 p.2.1 6) ∧
      max (width (run p.1 p.2.2 3)) 6 < width (run p.1 p.2.2 7) := by
  decide +kernel

theorem outside (hc : c ∈ targets) : ¬Grid c := by
  rw [← checked.1] at hc
  obtain ⟨⟨_,x,y⟩,mem,rfl⟩ := List.mem_map.mp hc
  obtain ⟨u,v⟩ := checked.2 _ mem
  intro hg
  rcases grid_iff.mp hg with h|h
  · exact Nat.not_le.mpr u (h x)
  · exact Nat.not_le.mpr v (h y)

/-! ## The archived 1494 witness with arbitrary zero padding

Formalization of notes/small-machines.md §4b. Each shifted tick removes
one low zero while the undropped scan acts on the remaining word.
-/

open SmallMachineCopyRaw

private theorem copy_zeros (x d : Nat) : A (x * 2^d) = A x * 2^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc, ← ih]
    generalize x * 2^d = y
    unfold A
    rw [scan_step SmallMachineCopyRaw.hf, show low (y*2) = 0 from Fin.ext (by
      simp [low]), Nat.mul_div_cancel _ (by decide : 0 < 2)]
    change 0 + 2 * scan 1494 0 y = _
    omega

private theorem copy_run (x d t : Nat) (ht : t ≤ d) :
    run 1494 (x * 2^d) t = orbit x t * 2^(d-t) := by
  induction t with
  | zero => simp [run, orbit]
  | succ t ih =>
    rw [run, ih (by omega), orbit]
    change A (orbit x t * 2^(d-t)) / 2 = _
    rw [copy_zeros, show d-t = d-(t+1)+1 by omega, Nat.pow_succ,
      ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]

private theorem padded_width {x : Nat} (hx : 0 < x) (d : Nat) :
    width (x * 2^d) = width x + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have pos := Nat.mul_pos hx (Nat.pow_pos (by decide : 0 < 2) (n := d))
    rw [Nat.pow_succ, ← Nat.mul_assoc, width, if_neg (by omega),
      Nat.mul_div_cancel _ (by decide : 0 < 2), ih, Nat.add_assoc]

theorem copy_record : width (orbit 4496667 190) = 244 := by decide +kernel

theorem copy_obstruction (hk : 0 < k) (ht : j+k ≤ 31) : ¬W 1494 j k b := by
  intro h
  have early (t : Nat) (lt : t < j+k) :
      width (run 1494 (4496667 * 2^(190+b)) t) ≤ 243+b := by
    rw [copy_run _ _ _ (by omega), padded_width (orbit_pos (by decide) _)]
    have bound (i : Nat) : width (orbit 4496667 i) ≤ 23 + 2*i := by
      induction i with
      | zero => decide +kernel
      | succ i ih =>
        have := width_rule (orbit_pos (show 0 < 4496667 by decide) i)
        rw [orbit]
        omega
    have := bound t
    omega
  have late := h.bound hk early 190
  rw [copy_run _ _ _ (by omega), padded_width (orbit_pos (by decide) _), copy_record] at late
  omega

end SmallMachineWidthAudit
