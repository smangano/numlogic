import LatticeReplay

/-! The invariant retains the original labels, their current values and
every past witness bit. Only the true maximum must retain eligibility.
Spurious extra rows are allowed at every step. -/
namespace Lattice2465.Replay

variable {n : Nat} {z : Fin n → Int} {j : Fin n} {c : Config}

structure Ready (c : Config) (z : Fin n → Int) (j : Fin n) : Prop where
  least : Least z c.p
  count : activeCount z c.p = c.a
  first : allEven z = false
  range : ∀ i, z j ≤ z i ∧ z i ≤ 0
  nz : z j ≠ 0
  bound : (z j).natAbs ≤ c.bound
  height : ∀ t, (orbit z t j).natAbs ^ c.a * 2^(c.a*t) ≤
    (z j).natAbs ^ c.a * 2^(c.p*activeCount z t)
  odd : ∀ t i, orbit z t i % 2 = 1 →
    3^(c.a-1) ≤ (3^c.a - 2^c.p) * (orbit z t i).natAbs

def history (z : Fin n → Int) (i : Fin n) : Nat → Nat
  | 0 => 0
  | t+1 => if allEven (orbit z t) then history z i t else
      history z i t * 2 + (orbit z t i % 2).toNat

def Tracks (z : Fin n → Int) (j : Fin n) (t : Nat) (rs : List Label) : Prop :=
  ∀ i, z i ≠ 0 → ∃ r ∈ rs, r.origin = z i ∧ r.value = orbit z t i ∧
    r.bits = history z i t ∧ (i = j → r.eligible = true)

variable {rs : List Label} {t : Nat}

theorem initial_tracks (h : Ready c z j) : Tracks z j 0 (initial c.bound) := by
  intro i nz
  have maxb := h.bound
  have := h.range i
  have val : -(((-z i - 1).toNat : Int)+1) = z i := by omega
  refine ⟨⟨z i, z i, 0, true⟩, List.mem_map.mpr ⟨(-z i-1).toNat,
    List.mem_range.mpr (by omega), ?_⟩, rfl, rfl, rfl, fun _ => rfl⟩
  simp only [val]

private theorem top_ge {r : Label} (mem : r ∈ rs) (e : r.eligible = true) :
    r.origin.natAbs ≤ top rs := by
  induction rs with
  | nil => contradiction
  | cons u us ih =>
    rw [top]
    rcases List.mem_cons.mp mem with eq | rest
    · rw [← eq, e]
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih rest) (Nat.le_max_right _ _)

private theorem moved_tracks (h : Ready c z j) (rep : Tracks z j t rs) :
    Tracks z j (t+1) ((rs.filter (keep c (allEven (orbit z t)))).map
      (move c (t+1) (activeCount z (t+1)) (allEven (orbit z t)))) := by
  intro i nz
  obtain ⟨r, mem, orig, v, mask, possible⟩ := rep i nz
  have kept : keep c (allEven (orbit z t)) r = true := by
    unfold keep
    rw [v]
    by_cases e : orbit z t i % 2 = 0
    · simp [e]
    have act : allEven (orbit z t) = false := by
      cases eq : allEven (orbit z t) with
      | false => rfl
      | true => exact False.elim (e ((of_decide_eq_true eq) i))
    simp [act, oddOK_iff, h.odd t i (by omega)]
  have step : branchVal (allEven (orbit z t)) r.value = orbit z (t+1) i := by
    rw [v, orbit, C, branchVal]
    split <;> rfl
  refine ⟨_, List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨mem, kept⟩, rfl⟩, orig, step, ?_, ?_⟩
  · simp only [move, mask, v, history]
  · rintro rfl
    simp [move, possible rfl, step, orig, Nat.shiftLeft_eq, h.height]

theorem advance_tracks (h : Ready c z j) (rep : Tracks z j t rs) :
    Tracks z j (t+1)
      (advance c (t+1) (activeCount z (t+1)) (allEven (orbit z t)) rs) := by
  have moved := moved_tracks h rep
  obtain ⟨s, sm, so, _, _, se⟩ := moved j h.nz
  have upper := top_ge sm (se rfl)
  rw [so] at upper
  intro i nz
  obtain ⟨r, mem, orig, v, mask, pos⟩ := moved i nz
  refine ⟨r, List.mem_filter.mpr ⟨mem, decide_eq_true ?_⟩, orig, v, mask, pos⟩
  have := h.range i
  rw [orig]
  exact Nat.le_trans (show (z i).natAbs ≤ (z j).natAbs by omega) upper

end Lattice2465.Replay
