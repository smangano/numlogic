import DepthFirst
import SmallMachineRankShadow
import SmallMachineUMersenne

/-!
# The first failure of one fixed family on four maps

All runs use positive seeds, no stopping cutoff and distinct endpoints.
The reader family and its state count are unchanged when the map changes.
-/

namespace SmallMachineRank.Depth.Controls
open SmallMachineRegular (width)
open SmallMachineU CollatzDescent

def miss (M x y : ℕ) : Prop :=
  x ≠ y ∧ ¬ ∃ R ∈ family M, R.cmp x y

private theorem larger {M x y : ℕ} (lt : width x < width y)
    (cap : width y ≤ width x + Nat.lcmUpto M) :
    miss M x y ↔ width y = width x + Nat.lcmUpto M := by
  rw [miss, family_iff]
  constructor
  · intro h
    have dvd : Nat.lcmUpto M ∣ width y - width x := by
      apply powers_dvd
      intro d hd
      apply (Nat.modEq_iff_dvd' lt.le).mp
      exact by_contra fun bad => h.2 (.inr ⟨d,hd,bad⟩)
    have := Nat.le_of_dvd (show 0 < width y - width x by omega) dvd
    omega
  · intro eq
    refine ⟨fun h => lt.ne (congrArg width h), ?_⟩
    rintro (⟨h,_⟩ | ⟨d,hd,diff⟩)
    · exact lt.ne h
    have dvd := divides_lcm (powers_mem M d hd).1 (powers_mem M d hd).2
    exact diff (by rw [eq, Nat.add_mod, Nat.mod_eq_zero_of_dvd dvd, Nat.add_zero, Nat.mod_mod])

theorem extreme {M x y : ℕ} (up : width y ≤ width x + Nat.lcmUpto M)
    (down : width x ≤ width y + Nat.lcmUpto M) :
    miss M x y ↔ width x = width y + Nat.lcmUpto M ∨
      width y = width x + Nat.lcmUpto M := by
  have pos := Nat.lcmUpto_pos M
  rcases lt_trichotomy (width x) (width y) with lt | eq | gt
  · rw [larger lt up, or_iff_right (by omega)]
  · rw [miss, family_iff]
    exact iff_of_false (fun h => h.2 (.inl ⟨eq,h.1⟩)) (by omega)
  · have swap : miss M x y ↔ miss M y x := by
      simp only [miss, family_iff, ne_comm (a := x) (b := y),
        eq_comm (a := width x) (b := width y)]
      simp only [ne_comm (a := width x % _) (b := width y % _)]
    rw [swap, larger gt down, or_iff_left (by omega)]

/-- Each positive even tick halves. Odd ticks preserve or gain one bit. -/
structure Rule (f : ℕ → ℕ) : Prop where
  pos : ∀ {x}, 0 < x → 0 < f x
  even : ∀ x, f (2*x) = x
  odd : ∀ x, x % 2 = 1 → width x ≤ width (f x) ∧ width (f x) ≤ width x + 1

variable {f : ℕ → ℕ} {x t M : ℕ}

private theorem half_width {y : ℕ} (hp : 0 < y) : width (2*y) = width y + 1 := by
  rw [width, ite_eq_right (by omega)]
  simp

theorem gap (F : Rule f) (hx : 0 < x) (t : ℕ) :
    width (f^[t] x) ≤ width x + t ∧ width x ≤ width (f^[t] x) + t ∧
    (width x = width (f^[t] x) + t ↔ 2^t ∣ x) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, pow_succ']
    by_cases even : 2 ∣ x
    · obtain ⟨z,rfl⟩ := even
      have hz : 0 < z := by omega
      rw [F.even, half_width hz, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
      have := ih hz
      omega
    · have h := F.odd x (by omega)
      have ih' := ih (F.pos hx)
      have no : ¬ 2 * 2^t ∣ x := fun d => even (dvd_trans (dvd_mul_right _ _) d)
      omega

theorem before (F : Rule f) (hx : 0 < x) (ht : t < Nat.lcmUpto M) :
    ¬ miss M x (f^[t] x) := by
  obtain ⟨u,d,_⟩ := gap F hx t
  rw [extreme (by omega) (by omega)]
  omega

theorem at_limit (F : Rule f) (hx : 0 < x) (M : ℕ) :
    miss M x (f^[Nat.lcmUpto M] x) ↔ 2^Nat.lcmUpto M ∣ x ∨
      width (f^[Nat.lcmUpto M] x) = width x + Nat.lcmUpto M := by
  obtain ⟨u,d,iff⟩ := gap F hx (Nat.lcmUpto M)
  rw [extreme u d, iff]

theorem attained (F : Rule f) (M : ℕ) :
    miss M (2^Nat.lcmUpto M) (f^[Nat.lcmUpto M] (2^Nat.lcmUpto M)) :=
  (at_limit F (Nat.two_pow_pos _) M).mpr (.inl (dvd_refl _))

theorem plus_rule : Rule step where
  pos := by intro x hx; unfold step; split <;> omega
  even := by intro x; simp [step]
  odd := by
    intro x ho
    exact ⟨width_mono (by unfold step; split <;> omega), (step_width x).1⟩

theorem minus_rule : Rule shadow where
  pos := by intro x hx; unfold shadow; split <;> omega
  even := by intro x; simp [shadow]
  odd := by
    intro x ho
    have h : x ≤ shadow x ∧ shadow x ≤ step x := by
      simp only [shadow, step, ite_eq_right (show x%2 ≠ 0 by omega)]
      omega
    exact ⟨width_mono h.1, (width_mono h.2).trans (step_width x).1⟩

/-- Neither sign of the shortcut can gain three bits in three ticks. -/
theorem slow (F : Rule f) (bound : ∀ n, 2 * (f n + 1) ≤ 3 * (n + 1))
    (hx : 0 < x) (ht : 3 ≤ Nat.lcmUpto M) :
    miss M x (f^[Nat.lcmUpto M] x) ↔ 2^Nat.lcmUpto M ∣ x := by
  rw [at_limit F hx]
  suffices hn : width (f^[Nat.lcmUpto M] x) ≠ width x + Nat.lcmUpto M from or_iff_left hn
  have three : f (f (f x)) ≤ x*2^2 + 3 := by
    have := bound x
    have := bound (f x)
    have := bound (f (f x))
    omega
  have size := width_mono three
  rw [width_plus hx (by decide : 3 < 2^2)] at size
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ht
  rw [hk, Nat.add_comm 3 k, Function.iterate_add_apply]
  have rest := (gap F (F.pos (F.pos (F.pos hx))) k).1
  change width (f^[k] (f (f (f x)))) ≠ _
  omega

theorem plus_miss (hx : 0 < x) (ht : 3 ≤ Nat.lcmUpto M) :
    miss M x (step^[Nat.lcmUpto M] x) ↔ 2^Nat.lcmUpto M ∣ x :=
  slow plus_rule (by intro n; unfold step; split <;> omega) hx ht

theorem minus_miss (hx : 0 < x) (ht : 3 ≤ Nat.lcmUpto M) :
    miss M x (shadow^[Nat.lcmUpto M] x) ↔ 2^Nat.lcmUpto M ∣ x :=
  slow minus_rule (by intro n; unfold shadow; split <;> omega) hx ht

/-- The escaping control from the project's window graph experiment. -/
def decoy (x : ℕ) := if x%2 = 0 then x/2 else 2*x+1

theorem decoy_grows (ho : x%2 = 1) : width (decoy x) = width x + 1 := by
  rw [decoy, ite_eq_right (by omega), Nat.mul_comm]
  exact width_plus (by omega : 0 < x) (by decide : 1 < 2^1)

theorem decoy_rule : Rule decoy where
  pos := by intro x hx; unfold decoy; split <;> omega
  even := by intro x; simp [decoy]
  odd := by intro x ho; rw [decoy_grows ho]; omega

theorem u_rule : Rule U where
  pos := positive
  even := by intro x; simp [U, SmallMachineFiveArithmetic.rule]
  odd := by intro x ho; rw [width_odd ho]; omega

theorem full_gain (F : Rule f) (rise : ∀ {z}, z%2 = 1 → width (f z) = width z + 1)
    (hx : 0 < x) (t : ℕ) :
    width (f^[t] x) = width x + t ↔ ∀ i < t, f^[i] x % 2 = 1 := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    have split : (∀ i < t+1, f^[i] x % 2 = 1) ↔
        x%2 = 1 ∧ ∀ i < t, f^[i] (f x) % 2 = 1 := by
      constructor
      · intro h
        exact ⟨h 0 (by omega),fun i hi => h (i+1) (by omega)⟩
      · rintro ⟨odd,h⟩ (_ | i) hi
        · exact odd
        · exact h i (by omega)
    rw [split, ← ih (F.pos hx), Function.iterate_succ_apply]
    rcases Nat.mod_two_eq_zero_or_one x with even | odd
    · have ub := (gap F (F.pos hx) t).1
      obtain ⟨z,rfl⟩ := Nat.dvd_of_mod_eq_zero even
      rw [F.even] at ub
      rw [F.even, half_width (by omega : 0 < z)]
      omega
    · rw [rise odd]
      omega

theorem u_miss (hx : 0 < x) (M : ℕ) :
    miss M x (U^[Nat.lcmUpto M] x) ↔
      2^Nat.lcmUpto M ∣ x ∨ 2^Nat.lcmUpto M ∣ x+1 := by
  have orbit_eq (i : ℕ) : U^[i] x = orbit x i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, orbit]
  rw [at_limit u_rule hx, full_gain u_rule width_odd hx, ← first_odd_iff]
  simp only [orbit_eq]

theorem decoy_miss (hx : 0 < x) (M : ℕ) :
    miss M x (decoy^[Nat.lcmUpto M] x) ↔ 2^Nat.lcmUpto M ∣ x ∨ x%2 = 1 := by
  rw [at_limit decoy_rule hx, full_gain decoy_rule decoy_grows hx]
  refine or_congr Iff.rfl ⟨fun h => h 0 (Nat.lcmUpto_pos _), ?_⟩
  intro odd i _
  clear * - odd i
  induction i with
  | zero => exact odd
  | succ i ih =>
    rw [Function.iterate_succ_apply', decoy, ite_eq_right (by omega)]
    omega

end SmallMachineRank.Depth.Controls
