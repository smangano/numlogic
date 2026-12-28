import OELCoverage
import SmallMachineRegular

/-!
# From one-tick coverage to a width bound and excluded words

A potential may bound the growth rate of a graph whose paths need not all
occur. For word exclusion, each source label must give the *exact* width
change. A one-sided edge bound alone does not imply this.
-/

namespace OELGrouping
open SmallMachineSlow
open SmallMachineRegular (width)
open OELCoverage (Reader last Covers)

structure Graph (n : Nat) where
  move : Fin n → Int
  edge : Fin n → Fin n → Bool

variable {n m c : Nat} {g : Graph n} {v : Nat → Fin n}

/-- The same edge relation in the one-tick checker's format. -/
def Graph.table (g : Graph n) (i j : Nat) : Option Int :=
  if hi : i < n then
    if hj : j < n then
      if g.edge ⟨i,hi⟩ ⟨j,hj⟩ then some (g.move ⟨i,hi⟩) else none
    else none
  else none

def gain (c x : Nat) : Int := (width (tick c x) : Int) - width x

def Tracks (c : Nat) (g : Graph n) (v : Nat → Fin n) : Prop :=
  ∀ x, g.edge (v x) (v (tick c x)) = true ∧ g.move (v x) = gain c x

theorem of_coverage {R : Reader m} (h : Covers c R (fun _ => true) g.table)
    (labels : ∀ x, R.label (last R R.root x) = (v x).val)
    (exactMove : ∀ x, g.move (v x) = gain c x) : Tracks c g v := by
  intro x
  have hEdge := (h x rfl).1
  rw [labels, labels] at hEdge
  refine ⟨?_, exactMove x⟩
  by_cases h' : g.edge (v x) (v (tick c x)) = true
  · exact h'
  simp [Graph.table, h'] at hEdge

/-- A feasible rate a/b and scaled allowance d. The potential may always
be translated to have minimum zero. Optimality is a separate question. -/
def Certificate (g : Graph n) (a b d : Int) (p : Fin n → Int) : Prop :=
  0 < b ∧ ∀ i, (0 ≤ p i ∧ p i ≤ d) ∧
    ∀ j, g.edge i j = true → b * g.move i - a ≤ p i - p j

instance (g : Graph n) (a b d : Int) (p : Fin n → Int) :
    Decidable (Certificate g a b d p) := by unfold Certificate; infer_instance

theorem Tracks.bound {a b d : Int} {p : Fin n → Int}
    (h : Tracks c g v) (cert : Certificate g a b d p) (x t : Nat) :
    b * ((width (run c x t) : Int) - width x) ≤ a * t + d := by
  have telescopes (k : Nat) :
      b * ((width (run c x k) : Int) - width x) ≤
        a * k + p (v x) - p (v (run c x k)) := by
    induction k with
    | zero => simp [run]
    | succ k ih =>
      obtain ⟨edge, obs⟩ := h (run c x k)
      have step := (cert.2 _).2 _ edge
      rw [obs, gain, Int.mul_sub] at step
      rw [Int.mul_sub] at ih
      rw [run, Int.mul_sub, Int.natCast_succ, Int.mul_add, Int.mul_one]
      omega
  have := telescopes t
  have := (cert.2 (v x)).1.2
  have := (cert.2 (v (run c x t))).1.1
  omega

/-- Compute possible starting vertices backwards, retaining all successors
that can begin the remaining word. -/
def Graph.starts (g : Graph n) : List Int → List (Fin n)
  | [] => List.finRange n
  | a :: w =>
    let suffix := g.starts w
    (List.finRange n).filter fun i => g.move i == a && suffix.any (g.edge i)

def trace (c x : Nat) : Nat → List Int
  | 0 => []
  | t+1 => gain c x :: trace c (tick c x) t

theorem Tracks.path (h : Tracks c g v) (x t : Nat) :
    v x ∈ g.starts (trace c x t) := by
  induction t generalizing x with
  | zero => exact List.mem_finRange _
  | succ t ih =>
    obtain ⟨edge, obs⟩ := h x
    simp only [trace, Graph.starts, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
      List.any_eq_true]
    exact ⟨List.mem_finRange _, obs, _, ih (tick c x), edge⟩

theorem Tracks.excludes (h : Tracks c g v) {w : List Int} (noPath : g.starts w = [])
    (x t : Nat) : trace c x t ≠ w := by
  intro eq
  have path := h.path x t
  rw [eq, noPath] at path
  contradiction

namespace Controls

/-- The alternating graph has one unit of growth per two edges. -/
def alternating : Graph 2 where
  move i := if i = 0 then 1 else 0
  edge i j := decide (i ≠ j)

theorem valid : Certificate alternating 1 2 1 (fun i => if i = 0 then 1 else 0) := by
  decide +kernel

theorem falsePotential : ¬ Certificate alternating 1 2 1 (fun _ => 0) := by
  decide +kernel

theorem falseRate : ¬ Certificate alternating 0 1 1 (fun i => if i = 0 then 1 else 0) := by
  decide +kernel

/-- Halving emits each bit unchanged and drops the first. Zero is
stationary and each positive input loses one bit. -/
def halve : Graph 2 where
  move i := if i = 0 then 0 else -1
  edge i j := decide (i = 1 ∨ j = 0)

def reader : Reader 2 := ⟨0, fun _ _ => 1, fun _ _ => 1, fun _ => 0, Fin.val⟩

def rows : List (OELCoverage.Row 2) :=
  [(⟨0,1,0,false⟩,-1), (⟨0,1,0,true⟩,-1), (⟨0,1,1,false⟩,-1), (⟨0,1,1,true⟩,-1)]

theorem covered : OELCoverage.Checked 7998 reader (fun _ => true) halve.table rows 0 := by
  decide +kernel

private theorem copy (x : Nat) : scan 7998 0 x = x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x = 0
    · subst x
      decide +kernel
    have bits : ∀ b, out 7998 0 b = b.val ∧ next 7998 0 b = 0 := by decide +kernel
    rw [scan, if_neg hx, (bits _).1, (bits _).2, ih _ (by omega)]
    simp only [low]
    omega

private theorem positive (x : Nat) : last reader 1 x = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [last]
    split
    · rfl
    · exact ih (x/2) (by omega)

theorem tracks : Tracks 7998 halve (last reader reader.root) := by
  refine of_coverage covered.sound (fun _ => rfl) ?_
  intro x
  rw [gain, tick, copy, width.eq_1 x, last]
  by_cases hx : x = 0
  · subst x
    decide +kernel
  · rw [if_neg hx, if_neg hx]
    change halve.move (last reader 1 (x / 2)) = _
    rw [positive]
    change (-1 : Int) = _
    omega

theorem bounded (x t : Nat) : width (run 7998 x t) ≤ width x := by
  have h : Certificate halve 0 1 0 (fun _ => 0) := by decide +kernel
  have := tracks.bound h x t
  omega

theorem forbidden (x t : Nat) : trace 7998 x t ≠ [0,-1] :=
  tracks.excludes (by decide +kernel) x t

end Controls
end OELGrouping
