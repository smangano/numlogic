import ScannerBoundary

/-!
# Boundary cycles above 138 on machine 11286

The general no-loop test applies to all seven unresolved representatives.
For 11286 we independently check the four finite witnesses from
experiments/SmallMachine11286Boundary.py. The witnesses include a least
period 16 cycle projecting to a least period 8 cycle. Completeness of
the finite search is a separate computational statement.
-/

namespace SmallMachine11286Boundary
open ScannerDuality

/-- The seven codes in SmallMachine14247Census.remaining_codes. -/
theorem seven {c : Nat} (hc : c ∈ [1494,14031,1611,11286,20358,23643,28724])
    (hf : SmallMachineSlow.Flushes c) : (ofCode c hf).Separates := by
  have check : ∀ m ∈ [1494,14031,1611,11286,20358,23643,28724],
      ∀ q b d, SmallMachineSlow.out m q b = SmallMachineSlow.out m q d → b = d :=
    by decide +kernel
  intro q b d e
  exact check c hc q b d (congrArg Fin.val e)

theorem seven_no_loop {c : Nat} (hc : c ∈ [1494,14031,1611,11286,20358,23643,28724])
    (hf : SmallMachineSlow.Flushes c) (x : Nat) : ¬ (ofCode c hf).Tower x x :=
  (ofCode c hf).no_loop (seven hc hf) x

/-- No external flush or separation assumption for any of the seven. -/
theorem all_seven : ∀ c ∈ [1494,14031,1611,11286,20358,23643,28724],
    ∃ hf : SmallMachineSlow.Flushes c, ∀ x, ¬ (ofCode c hf).Tower x x := by
  have ok : ∀ c ∈ [1494,14031,1611,11286,20358,23643,28724], SmallMachineSlow.Flushes c :=
    by decide +kernel
  exact fun c hc => ⟨ok c hc,seven_no_loop hc _⟩

def M : Scanner 3 := ofCode 11286 (by decide +kernel)

theorem separates : M.Separates := seven (c := 11286) (by decide) _

/-- A cycle with specified minimum, returning for the first time at p. -/
def Cycle (x p : Nat) :=
  Least M.tick x p ∧ ∀ t, x ≤ steps M.tick x t

def Check (x p j : Nat) :=
  0 < p ∧ steps M.tick x p = x ∧
    ∀ i : Fin p, (i.val = 0 ∨ x < steps M.tick x i.val) ∧
      M.after M.start (steps M.tick x i.val) j = M.start

instance (x p j : Nat) : Decidable (Check x p j) := by unfold Check; infer_instance

theorem checked {x p j : Nat} (h : Check x p j) : Cycle x p ∧ M.Permanent x j := by
  obtain ⟨pos,ret,small⟩ := h
  have orbit (t : Nat) :
      (t%p = 0 ∨ x < steps M.tick x t) ∧ M.Reset (steps M.tick x t) j := by
    rw [Scanner.cycle_steps ret t]
    exact small ⟨_,Nat.mod_lt t pos⟩
  refine ⟨⟨⟨pos,ret,?_⟩,?_⟩,fun t => (orbit t).2⟩
  · intro d hd eq
    by_cases lt : d < p
    · have bad : d = 0 ∨ x < steps M.tick x d := (small ⟨d,lt⟩).1
      omega
    · omega
  · intro t
    rcases (orbit t).1 with h | h
    · rw [Scanner.cycle_steps ret t,h,steps]
      exact Nat.le_refl _
    · exact Nat.le_of_lt h

theorem base : Cycle 138 8 := (checked (j := 0) (by decide +kernel)).1

/-- The high orbit agrees at every tick, including after wrapping
around a shorter high period. -/
def Above (x p j : Nat) :=
  Cycle x p ∧ M.Permanent x j ∧ ∀ t, steps M.tick x t / 2^j = steps M.tick 138 t

theorem above {x p j : Nat} (h : Check x p j) (split : x / 2^j = 138) :
    Above x p j := by
  obtain ⟨cyc,cut⟩ := checked h
  exact ⟨cyc,cut,fun t => by rw [M.project cut,split]⟩

theorem eight : Above 35545 8 8 := above (by decide +kernel) (by decide)
theorem fourteen : Above 2274912 8 14 := above (by decide +kernel) (by decide)
theorem twenty : Above 145594370 8 20 := above (by decide +kernel) (by decide)
theorem doubled : Above 145594580 16 20 := above (by decide +kernel) (by decide)

theorem lift_of_above {x p j : Nat} (h : Above x p j) (hj : 0 < j) (pos : 0 < x) :
    M.Lift 138 x := by
  have e : x / 2^j = 138 := h.2.2 0
  refine ⟨⟨8,base.1.1,base.1.2.1⟩,by decide,
    ⟨p,h.1.1.1,h.1.1.2.1⟩,pos,j,0,hj,h.2.1,?_⟩
  rw [e]
  exact fun _ => rfl

/-- Both an unchanged period and a strict doubling occur at the
same cut on the same high cycle. -/
theorem same_cut :
    M.Lift 138 145594370 ∧ M.Lift 138 145594580 ∧
    Least M.tick 138 8 ∧ Least M.tick 145594370 8 ∧ Least M.tick 145594580 16 :=
  ⟨lift_of_above twenty (by decide) (by decide), lift_of_above doubled (by decide) (by decide),
    base.1, twenty.1.1, doubled.1.1⟩

/-- Exact low residues seen whenever the high cycle is back at 138. -/
theorem phase_zero :
    145594370 = 138*2^20 + 890882 ∧
    steps M.tick 145594370 8 = 138*2^20 + 890882 ∧
    145594580 = 138*2^20 + 891092 ∧
    steps M.tick 145594580 8 = 138*2^20 + 891732 ∧
    steps M.tick (138*2^20 + 891732) 8 = 138*2^20 + 891092 := by decide +kernel

theorem necessary_growth (x p : Nat → Nat)
    (edges : ∀ i, M.Lift (x i) (x (i+1)))
    (periods : ∀ i, Least M.tick (x i) (p i)) (k : Nat) :
    ∃ i, k ≤ i ∧ 2*p i ≤ p (i+1) := M.tower_jumps separates x p edges periods k

end SmallMachine11286Boundary
