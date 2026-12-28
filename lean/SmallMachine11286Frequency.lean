import SmallMachine11286Firing

/-!
# From finite checks to a frequency bound on 11286

The interval induction is kernel checked. The hypotheses about the 154
masks and the visits to 943 marked values are discharged externally in
experiments/SmallMachine11286Frequency.py, NOT by this module.
The sharpness example and exclusion of the six cycles need no hypotheses.
-/

namespace SmallMachine11286Frequency
open SmallMachineSlow SmallMachinePump SmallMachine11286Gray

def excluded : List Nat :=
  [0,1, 2,3,4,6,9,13,19,28,10,15,14,5,7, 8,12,18,27, 21,31,38,57,
   23,26,39,50,75,112,40,60,58]

def atTime (x n : Nat) := run 11286 x n

theorem outside (x n : Nat) (h : x ∉ excluded) : atTime x n ∉ excluded := by
  have incoming : ∀ z ∈ excluded, ∃ y ∈ excluded, tick 11286 y = z := by decide +kernel
  induction n with
  | zero => exact h
  | succ n ih =>
    intro hit
    obtain ⟨y,hy,he⟩ := incoming _ hit
    have eq : y = atTime x n := (SmallMachinePermutation.bijection (c := 11286) (.inl rfl)).1 he
    exact ih (eq ▸ hy)

/-- The observations include the start, up to but excluding time n. -/
def active (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => active x n + if fires (atTime x n) then 1 else 0

def score (x n : Nat) : Int := 2 * (n : Int) - 5 * (active x n : Int)

private theorem compose (x u v : Nat) : atTime (atTime x u) v = atTime x (u+v) :=
  (run_add _ _ _ _).symm

private theorem split_score (x u v : Nat) :
    score x (u+v) = score x u + score (atTime x u) v := by
  have h : active x (u+v) = active x u + active (atTime x u) v := by
    induction v with
    | zero => rfl
    | succ v ih =>
      rw [← Nat.add_assoc, active]
      conv => rhs; rhs; rw [active]
      rw [ih,compose, Nat.add_assoc]
  unfold score
  rw [h]
  omega

/-- A partition at the cut immediately before z. The backward segment
ends just before z. The forward segment starts with z itself. -/
structure Local (z : Nat) where
  left : Nat
  right : Nat
  lo : Int
  hi : Int
  lpos : 0 < left
  rpos : 0 < right
  nonnegLo : 0 ≤ lo
  nonnegHi : 0 ≤ hi
  total : lo + hi ≤ 40
  before : ∀ x i, i < left → atTime x i = z → score x i ≤ lo
  after : ∀ i, i < right → score z i ≤ hi
  payLeft : ∀ x, atTime x left = z → score x left ≤ -40
  payRight : score z right ≤ -40

/-- The two external obligations. An interval with no marked observation
avoids every mask. The finite automaton actually gives 14 on this case. -/
structure Certificate (marked : Nat → Prop) : Prop where
  clear : ∀ x n, (∀ i, i < n → ¬marked (atTime x i)) → score x n ≤ 14
  cut : ∀ z, z ∉ excluded → marked z → Nonempty (Local z)

theorem bound {marked : Nat → Prop} (cert : Certificate marked) (x n : Nat)
    (hx : x ∉ excluded) : score x n ≤ 40 := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases no : ∀ i, i < n → ¬marked (atTime x i)
    · have := cert.clear _ _ no
      omega
    have yes : ∃ i, i < n ∧ marked (atTime x i) := by
      apply Classical.byContradiction
      exact fun hn => no (fun i lt h => hn ⟨i,lt,h⟩)
    obtain ⟨i, lt, hit⟩ := yes
    obtain ⟨c⟩ := cert.cut _ (outside x i hx) hit
    have l : score x i ≤ c.lo := by
      by_cases short : i < c.left
      · exact c.before x i short rfl
      have lp := c.lpos
      have old := ih (i-c.left) (by omega) x hx
      have pay := c.payLeft (atTime x (i-c.left)) (by rw [compose, Nat.sub_add_cancel (by omega)])
      have eq := split_score x (i-c.left) c.left
      rw [Nat.sub_add_cancel (by omega)] at eq
      have := c.nonnegLo
      omega
    have r : score (atTime x i) (n-i) ≤ c.hi := by
      by_cases short : n-i < c.right
      · exact c.after _ short
      have rp := c.rpos
      have rest := ih (n-i-c.right) (by omega) (atTime (atTime x i) c.right)
        (outside _ _ (outside x i hx))
      have pay := c.payRight
      have eq := split_score (atTime x i) c.right (n-i-c.right)
      rw [Nat.add_sub_of_le (by omega)] at eq
      have := c.nonnegHi
      omega
    have total := c.total
    have eq := split_score x i (n-i)
    rw [Nat.add_sub_of_le (by omega)] at eq
    omega

theorem frequency {marked : Nat → Prop} (cert : Certificate marked) (x s n : Nat)
    (hx : x ∉ excluded) : 2*n ≤ 5 * active (atTime x s) n + 40 := by
  have := bound cert _ n (outside x s hx)
  unfold score at this
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sharp : 449 ∉ excluded ∧ active 449 60 = 16 ∧ score 449 60 = 40 := by
  decide +kernel

end SmallMachine11286Frequency
