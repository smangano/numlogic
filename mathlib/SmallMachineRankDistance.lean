import SmallMachineRankShiftCount
import Mathlib.Data.Nat.Find

/-!
# Distance to the next marked value

A set meeting every positive orbit yields a natural-valued ranking.
Count a hit at tick zero, so the rank drops by one at every unmarked
seed. At a marked seed it is zero and cannot drop at all.

Conversely, for any well-founded comparison, its positive seeds with
no drop in a full width of ticks form such a set. Ranking by distance
to this set preserves the exact failure sets for all cutoffs. The
construction uses the orbit itself and asserts no finite-state bound.
-/

namespace SmallMachineRank.Entropy

open SmallMachineRegular SmallMachineFiveArithmetic

/-- Every positive orbit hits M, possibly at tick zero. Values of M at
zero are irrelevant because the shortcut map preserves positivity. -/
def HitsAll (M : ℕ → Prop) : Prop :=
  ∀ z : ℕ, 0 < z → ∃ t : ℕ, M (Nat.repeat (rule false) t z)

/-- Least hitting time. The fallback value only totalizes the definition
outside orbits known to hit the set. -/
noncomputable def distance (M : ℕ → Prop) (z : ℕ) : ℕ := by
  classical
  exact if h : ∃ t : ℕ, M (Nat.repeat (rule false) t z) then Nat.find h else 0

def distanceOrder (M : ℕ → Prop) : Rel := fun x y => distance M y < distance M x

/-- Marked positive seeds of exactly n bits. -/
noncomputable def markersAt (M : ℕ → Prop) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2^n)).filter (fun z => 0 < z ∧ width z = n ∧ M z)

@[simp] theorem mem_markersAt {M : ℕ → Prop} {z n : ℕ} :
    z ∈ markersAt M n ↔ 0 < z ∧ width z = n ∧ M z := by
  classical
  rw [markersAt, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  open SmallMachineU.EnvelopeLower Low in
    have lt := value_bound (bits z)
    rwa [value_bits, bits_length, h.2.1] at lt

private theorem orbit_pos (z : ℕ) (hz : 0 < z) (t : ℕ) :
    0 < Nat.repeat (rule false) t z := by
  induction t with
  | zero => exact hz
  | succ i ih =>
    let y := Nat.repeat (rule false) i z
    change 0 < rule false y
    change 0 < y at ih
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · rw [rule, if_pos h]; omega
    rw [show y = 2*(y/2)+1 by omega, shortcut]
    omega

theorem distance_trans (M : ℕ → Prop) : Trans (distanceOrder M) :=
  fun _ _ _ _ _ _ h₁ h₂ => Nat.lt_trans h₂ h₁

theorem distance_wf (M : ℕ → Prop) : WellFounded (Edge (distanceOrder M)) :=
  (measure (distance M)).wf.mono fun _ _ h => h.2.2

theorem distance_hits {M : ℕ → Prop} (hit : HitsAll M) {z : ℕ} (hz : 0 < z) :
    M (Nat.repeat (rule false) (distance M z) z) := by
  classical
  rw [distance, dif_pos (hit z hz)]
  exact Nat.find_spec (hit z hz)

theorem distance_min {M : ℕ → Prop} {z t : ℕ}
    (hit : M (Nat.repeat (rule false) t z)) : distance M z ≤ t := by
  classical
  have some : ∃ i : ℕ, M (Nat.repeat (rule false) i z) := ⟨t,hit⟩
  rw [distance, dif_pos some]
  exact Nat.find_min' some hit

theorem distance_zero {M : ℕ → Prop} (hit : HitsAll M) {z : ℕ} (hz : 0 < z) :
    distance M z = 0 ↔ M z := by
  constructor
  · intro eq
    have h := distance_hits hit hz
    rw [eq] at h
    exact h
  · intro h
    exact Nat.eq_zero_of_le_zero (distance_min (M:=M) (z:=z) (t:=0) h)

/-- The rank decreases by exactly one on every step outside M. -/
theorem distance_next {M : ℕ → Prop} (hit : HitsAll M) {z : ℕ} (hz : 0 < z)
    (away : ¬ M z) : distance M z = distance M (rule false z) + 1 := by
  have first := distance_hits hit hz
  have hp : 0 < rule false z := orbit_pos z hz 1
  have next := distance_hits hit hp
  have shift (t : ℕ) :
      Nat.repeat (rule false) (t+1) z = Nat.repeat (rule false) t (rule false z) := by
    rw [Nat.add_comm, repeat_add]
    rfl
  have upper : distance M z ≤ distance M (rule false z) + 1 :=
    distance_min (by rwa [shift])
  have nz : distance M z ≠ 0 := fun h => away ((distance_zero hit hz).mp h)
  rw [show distance M z = distance M z - 1 + 1 by omega, shift] at first
  have lower := distance_min first
  omega


/-- At a positive width, the failures are exactly the marked seeds
whose tested orbit segment stays above the cutoff. The same statement
holds at width zero, since then no seed passes the cutoff. -/
theorem distance_failure_iff {M : ℕ → Prop} (hit : HitsAll M) {cut n z : ℕ} :
    z ∈ failures (distanceOrder M) cut n ↔ z ∈ markersAt M n ∧
      ∀ i, i ≤ n → cut < Nat.repeat (rule false) i z := by
  rw [mem_failures, mem_markersAt]
  constructor
  · rintro ⟨len,safe,miss⟩
    have hz : 0 < z := Nat.lt_of_le_of_lt (Nat.zero_le cut) (safe 0 (Nat.zero_le n))
    have hn := width_pos.mpr hz
    refine ⟨⟨hz,len,?_⟩,safe⟩
    by_contra away
    apply miss 1 (Nat.zero_lt_succ _) (by omega)
    change distance M (rule false z) < distance M z
    rw [distance_next hit hz away]
    exact Nat.lt_succ_self _
  · rintro ⟨⟨hz,len,mark⟩,safe⟩
    refine ⟨len,safe,?_⟩
    intro i _ _
    rw [distanceOrder, (distance_zero hit hz).mpr mark]
    exact Nat.not_lt_zero _

theorem distance_failure_bound {M : ℕ → Prop} (hit : HitsAll M) (cut n : ℕ) :
    (failures (distanceOrder M) cut n).card ≤ (markersAt M n).card :=
  Finset.card_le_card fun _ hz => ((distance_failure_iff hit).mp hz).1

theorem distance_failures_zero {M : ℕ → Prop} (hit : HitsAll M) (n : ℕ) :
    failures (distanceOrder M) 0 n = markersAt M n := by
  ext z
  rw [distance_failure_iff hit]
  exact ⟨And.left, fun h => ⟨h,fun i _ => orbit_pos z (mem_markersAt.mp h).1 i⟩⟩

/-- The marker set extracted from a comparison is intrinsic to that
comparison, independent of the cutoff. -/
def noDrop (R : Rel) (z : ℕ) : Prop :=
  0 < z ∧ ∀ i : ℕ, 0 < i → i ≤ width z → ¬ R z (Nat.repeat (rule false) i z)

/-- Follow a witnessed drop and repeat. Well-founded induction guarantees
that an orbit reaches a seed where no such drop exists. Transitivity
is unnecessary for this direction. -/
theorem noDrop_hits {R : Rel} (wf : WellFounded (Edge R)) : HitsAll (noDrop R) := by
  intro z
  induction z using wf.induction with
  | h x ih =>
    intro hx
    by_cases step : ∃ i : ℕ, 0 < i ∧ i ≤ width x ∧ R x (Nat.repeat (rule false) i x)
    · obtain ⟨i,_,_,drop⟩ := step
      have pos := orbit_pos x hx i
      obtain ⟨j,hit⟩ := ih _ ⟨hx,pos,drop⟩ pos
      exact ⟨i+j,by rw [repeat_add]; exact hit⟩
    · exact ⟨0,hx,fun i hp le h => step ⟨i,hp,le,h⟩⟩

/-- For this specific finite-window test, distance to the no-drop set
reproduces every failure of the original well-founded relation and
introduces no new ones. It need not preserve individual comparisons. -/
theorem distance_reproduces {R : Rel} (wf : WellFounded (Edge R)) (cut n : ℕ) :
    failures (distanceOrder (noDrop R)) cut n = failures R cut n := by
  ext z
  rw [distance_failure_iff (noDrop_hits wf), mem_markersAt, mem_failures]
  constructor
  · rintro ⟨⟨_,len,_,miss⟩,safe⟩
    exact ⟨len,safe,fun i hp le => miss i hp (by omega)⟩
  · rintro ⟨len,safe,miss⟩
    have hz : 0 < z := Nat.lt_of_le_of_lt (Nat.zero_le cut) (safe 0 (Nat.zero_le n))
    exact ⟨⟨hz,len,hz,fun i hp le => miss i hp (by omega)⟩,safe⟩

end SmallMachineRank.Entropy
