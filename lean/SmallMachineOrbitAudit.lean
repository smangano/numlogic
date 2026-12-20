import SmallMachineFamilies
import SmallMachineRankCore
import SmallMachineWideCycles

/-! # What a single cycle excludes

A strict ranking above 1 is the property used for U. These machines ask
for eventual repetition instead. The distinction matters even when we
assume no bound at all on the complexity of the comparison.
-/
namespace SmallMachineOrbitAudit
open SmallMachineSlow SmallMachinePump SmallMachineFamilies SmallMachineRank

/-- Code, seed, least period. Only forward ticks are trusted. -/
def cycles : List (Nat × Nat × Nat) :=
  [(315,614,2), (321,682,2), (1494,0x1d3cbdf3575,12), (9450,682,2),
   (10134,682,2), (13814,298,6), (13815,1365,15), (13820,4095,14),
   (14031,45193,18), (14247,15,6), (14252,2730,2), (17169,15,5),
   (17262,341,2), (23649,511,1), (25902,1023,1), (28350,511,1),
   (40338,585,4), (40374,682,10), (40554,895,10), (1611,1154,8),
   (11286,2302,4), (20358,577,8), (23643,0x92a2bb,8), (28724,2303,4)]

def floorFor (c : Nat) := if c = 14247 ∨ c = 17169 then 15 else 256

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked : cycles.map Prod.fst = targets ∧ ∀ r ∈ cycles,
    0 < r.2.2 ∧ run r.1 r.2.1 r.2.2 = r.2.1 ∧
    ∀ t ∈ List.range r.2.2, floorFor r.1 ≤ run r.1 r.2.1 t ∧
      (0 < t → run r.1 r.2.1 t ≠ r.2.1) := by
  decide +kernel

variable {c x p : Nat}

private theorem repeat_index (hp : 0 < p) (eq : run c x p = x) (t : Nat) :
    ∃ i < p, run c x t = run c x i := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < p
    · exact ⟨t,h,rfl⟩
    rw [show t = p + (t-p) by omega, run_add, eq]
    exact ih (t-p) (by omega)

theorem high_cycle (hc : c ∈ targets) :
    ∃ x p, 0 < p ∧ run c x p = x ∧ ∀ t, floorFor c ≤ run c x t := by
  rw [← checked.1] at hc
  obtain ⟨⟨a,y,n⟩,hm,rfl⟩ := List.mem_map.mp hc
  obtain ⟨pos,eq,high⟩ := checked.2 _ hm
  refine ⟨y,n,pos,eq,fun t => ?_⟩
  obtain ⟨i,hi,e⟩ := repeat_index pos eq t
  rw [e]
  exact (high i (List.mem_range.mpr hi)).1

/-- Even a nonregular well-founded comparison must omit an edge on
this particular orbit. This says nothing against permitting cycles. -/
theorem must_skip (hc : c ∈ targets) {R : Rel} (wf : WellFounded (Edge R)) :
    ∃ y, floorFor c ≤ y ∧ floorFor c ≤ tick c y ∧ ¬R y (tick c y) := by
  obtain ⟨seed,_,_,_,high⟩ := high_cycle hc
  have lo : 1 < floorFor c := by unfold floorFor; split <;> decide
  have aux (z : Nat) (acc : Acc (Edge R) z) :
      ∀ t, z = run c seed t →
      ∃ y, floorFor c ≤ y ∧ floorFor c ≤ tick c y ∧ ¬R y (tick c y) := by
    induction acc with
    | intro z _ ih =>
      rintro t rfl
      have a := high t
      have b : floorFor c ≤ tick c (run c seed t) := high (t+1)
      by_cases h : R (run c seed t) (tick c (run c seed t))
      · exact ih _ ⟨by omega,by omega,h⟩ (t+1) rfl
      · exact ⟨_,a,b,h⟩
  exact aux seed (wf.apply _) 0 rfl

theorem no_ranking (hc : c ∈ targets) (R : Rel) : ¬Ranking (tick c) R := by
  rintro ⟨_,_,drop,wf⟩
  obtain ⟨y,hy,_,miss⟩ := must_skip hc wf
  have : 1 < floorFor c := by unfold floorFor; split <;> decide
  exact miss (drop y (by omega))

/-- At every delay and gap some phase of the cycle defeats strict
growth. The lower bound holds at every tick, including the start. -/
theorem no_growth_on_cycle (hp : 0 < p) (eq : run c x p = x)
    {b : Nat} (high : ∀ i < p, b ≤ run c x i) (j k : Nat) :
    ∃ y, (∀ t, b ≤ run c y t) ∧ run c y (j+k) ≤ run c y j := by
  have above (s t : Nat) : b ≤ run c (run c x s) t := by
    obtain ⟨i,hi,e⟩ := repeat_index hp eq (s+t)
    rw [← run_add,e]
    exact high i hi
  apply Classical.byContradiction
  intro no
  have grow (t : Nat) : run c x (t+j) < run c x (t+k+j) := by
    rw [show t+k+j = t+(j+k) by omega, run_add, run_add c x t (j+k)]
    exact Nat.lt_of_not_ge (fun le => no ⟨_,above t,le⟩)
  have lower (n : Nat) : n ≤ run c x (n*k+j) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [Nat.succ_mul]
      exact Nat.lt_of_le_of_lt ih (grow (n*k))
  obtain ⟨m,hm⟩ := SmallMachineBound.finite_max (run c x) p
  obtain ⟨i,hi,e⟩ := repeat_index hp eq ((m+1)*k+j)
  have h := lower (m+1)
  rw [e] at h
  have := hm i hi
  omega

theorem arbitrary_gap (hc : c ∈ targets) (j k : Nat) :
    ∃ y, (∀ t, floorFor c ≤ run c y t) ∧ run c y (j+k) ≤ run c y j := by
  obtain ⟨y,n,hp,eq,high⟩ := high_cycle hc
  exact no_growth_on_cycle hp eq (fun i _ => high i) j k

/-- The existing 16-cycles give much larger thresholds for these two. -/
theorem wide_gap {w : Nat} (h : SmallMachineWideCycles.Cycle16 c w x) (j k : Nat) :
    ∃ y, (∀ t, 2^w ≤ 2 * run c y t) ∧ run c y (j+k) ≤ run c y j := by
  have high (i : Nat) (hi : i < 16) : (2^w + 1)/2 ≤ run c x i := by
    by_cases z : i = 0
    · subst i; rw [run]; have := h.2.1; omega
    have := (h.2.2.2.2 i (by omega) hi).2.1
    omega
  obtain ⟨y,hy,le⟩ := no_growth_on_cycle (by decide) h.2.2.2.1 high j k
  exact ⟨y,fun t => by have := hy t; omega,le⟩

end SmallMachineOrbitAudit
