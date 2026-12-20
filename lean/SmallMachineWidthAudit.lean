import SmallMachineFamilies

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

private theorem fits (x : Nat) : x < 2 ^ width x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [width]
    split
    · subst x; decide
    · have := ih (x/2) (by omega)
      rw [Nat.pow_succ]
      omega

/-- A successful test implies eventual repetition for every finite input.
The first j+k iterates supply an orbit-specific initial bound. -/
theorem W.cycles (h : W c j k b) (hf : Flushes c) (hk : 0 < k) : Cycles c := by
  refine ⟨hf, fun x => repeat_of_bounded ?_⟩
  obtain ⟨m,hm⟩ := finite_max (fun i => width (run c x i)) (j+k)
  have bound (i : Nat) : width (run c x i) ≤ max m b := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases early : i < j+k
      · exact Nat.le_trans (hm i early) (Nat.le_max_left _ _)
      have step := h (run c x (i-(j+k)))
      rw [← run_add, ← run_add, show i-(j+k)+(j+k) = i by omega,
        show i-(j+k)+j = i-k by omega] at step
      have := ih (i-k) (by omega)
      omega
  exact ⟨2 ^ max m b, fun i =>
    Nat.le_trans (Nat.le_of_lt (fits _)) (Nat.pow_le_pow_right (by decide) (bound i))⟩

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

end SmallMachineWidthAudit
