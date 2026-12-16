import SmallMachineRankCutScan
import SmallMachineRankCutEdge
import SmallMachineRankCutCollision

/-!
# A width bound for failed ranking windows (Corollary 9)

Start with the arbitrarily large failing segments of Theorem 1. At each
internal cut, retain one arithmetic discrepancy and one comparison state
per tick. A repeated signature allows simultaneous deletion, preserving
the actual Collatz segment and every failure to rank below its start.

A reader checking arbitrary padded words needs additional information.
Restricting cuts to the common interior of genuine iterates saves that
overhead. The factor 6 below works with either end aligned.
-/

namespace SmallMachineRank
open SmallMachineRegular SmallMachineU SmallMachineU.EnvelopeLower
open SmallMachineFiveArithmetic

namespace Cut

/-- The x-track at time t. -/
abbrev atTime (x t : Nat) := Nat.repeat (rule false) t x

/-- Every later term in this window fails comparison with its first term. -/
def Misses (R : Rel) (x r : Nat) : Prop :=
  ∀ t, 0 < t → t ≤ r → ¬R x (atTime x t)

variable {q : Nat} {D : DFA Bool q} {high : Bool} {R : Rel}

/-- Any two lengths on an r-step segment differ by at most r. -/
theorem width_spread {r i j : Nat} (x : Nat) (hi : i ≤ r) (hj : j ≤ r) :
    width (atTime x i) ≤ width (atTime x j) + r := by
  unfold atTime
  by_cases le : j ≤ i
  · have := width_ceiling collatz_unit (Nat.repeat (rule false) j x) (i-j)
    rw [← repeat_add,Nat.add_sub_of_le le] at this
    omega
  have := width_floor collatz_unit (Nat.repeat (rule false) i x) (j-i)
  rw [← repeat_add,Nat.add_sub_of_le (by omega : i ≤ j)] at this
  omega

/-- The k-th pair of entries controls the edge k → k+1 and the
comparison between the initial seed and its (k+1)-st iterate. -/
def entry (high : Bool) (D : DFA Bool q) (x i k : Nat) : Fin 6 × Fin q :=
  (carry high (atTime x k) i, state high D x (atTime x (k+1)) i)

/-- Matching all entries allows exactly the same block deletion on
every track. The resulting words are consecutive iterates again. -/
theorem splice_window {x i j r : Nat} (hi : 0 < i) (ij : i < j)
    (wide : ∀ k, k ≤ r → j < width (atTime x k))
    (same : ∀ k, k < r → entry high D x i k = entry high D x j k) :
    ∀ k, k ≤ r → atTime (splice high x i j) k = splice high (atTime x k) i j := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    change rule false (atTime (splice high x i j) k) = _
    rw [ih (by omega)]
    exact splice_rule high hi ij (wide k (by omega)) (wide (k+1) hk)
      (congrArg Prod.fst (same k hk))

/-- Delete a nonempty interval of columns, keeping all comparisons false
and reducing every bit length by the same positive amount. -/
theorem shorten (ok : Realizes high D R) {x r : Nat} (fail : Misses R x r)
    (wide : ∀ k, k ≤ r → (6*q)^r+1 < width (atTime x k)) :
    ∃ y d : Nat, 0 < d ∧ d ≤ (6*q)^r ∧ Misses R y r ∧
      ∀ k, k ≤ r → width (atTime y k) + d = width (atTime x k) := by
  obtain ⟨i,j,hi,ij,cap,same⟩ := collide (r:=r) (entry high D x)
  have room (k) (h : k ≤ r) := Nat.lt_of_le_of_lt cap (wide k h)
  have orbitEq := splice_window hi ij room same
  refine ⟨splice high x i j,j-i,by omega,by omega,?_,?_⟩
  · intro t pos le
    cases t with
    | zero => omega
    | succ k =>
      rw [orbitEq _ le, same_comparison (x:=x) ok hi ij (room 0 (Nat.zero_le _))
        (room _ le) (congrArg Prod.snd (same k le))]
      exact fail _ pos le
  · intro k hk
    rw [orbitEq k hk,width_splice high hi ij (room k hk)]
    have := room k hk
    omega

/-- Strong induction on the width of the seed. If even one term is too
wide, every track has enough internal columns for the deletion. -/
theorem compress (ok : Realizes high D R) {K r L : Nat}
    (budget : (6*q)^r ≤ L) (space : (6*q)^r+1 < K+L)
    {x : Nat} (fail : Misses R x r)
    (floor : ∀ k, k ≤ r → K ≤ width (atTime x k)) :
    ∃ y, Misses R y r ∧ ∀ k, k ≤ r →
      K ≤ width (atTime y k) ∧ width (atTime y k) < K+r+L := by
  generalize e : width x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases fits : ∀ k, k ≤ r → width (atTime x k) < K+r+L
    · exact ⟨x,fail,fun k hk => ⟨floor k hk,fits k hk⟩⟩
    have long (i : Nat) (bound : i ≤ r) : K+L ≤ width (atTime x i) := by
      apply Nat.le_of_not_gt
      intro small
      apply fits
      intro k hk
      have := width_spread x hk bound
      omega
    obtain ⟨y,d,pos,cap,again,eq⟩ :=
      shorten ok fail (fun i hi => Nat.lt_of_lt_of_le space (long i hi))
    have shorter : width y < n := by
      have first : width y + d = width x := eq 0 (Nat.zero_le _)
      omega
    refine ih (width y) shorter again ?_ rfl
    intro k hk
    have := eq k hk
    have := long k hk
    omega

end Cut

open Cut

/-- A q-state presentation of an order. The parameter is kept explicit
so the theorem applies to the actual state count of the given reader. -/
def Presented (q : Nat) (R : Rel) : Prop :=
  ∃ high : Bool, ∃ D : DFA Bool q, Realizes high D R

/-- Width band version of failed_window, allowing any sufficiently large
signature budget L. All r+1 states are in the band, including both ends. -/
theorem band_of_budget {q : Nat} {R : Rel} (reg : Presented q R)
    (tr : Trans R) (wf : WellFounded (Edge R)) {B r K L : Nat}
    (start : width B < K) (budget : (6*q)^r ≤ L) (space : (6*q)^r+1 < K+L) :
    ∃ x, (∀ i, i ≤ r → B < atTime x i ∧ K ≤ width (atTime x i) ∧
        width (atTime x i) < K+r+L) ∧
      (∀ d, 0 < d → d ≤ r → ¬R x (atTime x d)) := by
  obtain ⟨high,D,ok⟩ := reg
  obtain ⟨x,wider,bad⟩ := failed_window ok.regular tr wf (2^K-1) r
  have floor (k) (hk : k ≤ r) : K ≤ width (atTime x k) := by
    have := width_mono (Nat.le_of_lt (wider k hk))
    rwa [mersenne_width_input] at this
  obtain ⟨y,miss,band⟩ := compress ok budget space bad floor
  refine ⟨y,?_,miss⟩
  intro k hk
  have inside := band k hk
  exact ⟨Nat.lt_of_not_ge (fun le =>
    Nat.not_lt_of_ge (width_mono le) (Nat.lt_of_lt_of_le start inside.1)),inside⟩

/-- Stronger form for every positive cutoff B. Six possibilities for
the edge discrepancy suffice, independent of the alignment. -/
theorem six_state_bound {q : Nat} {R : Rel} (reg : Presented q R)
    (tr : Trans R) (wf : WellFounded (Edge R)) {B r K : Nat}
    (positive : 0 < B) (start : width B < K) :
    ∃ x, (∀ i, i ≤ r → B < atTime x i ∧ K ≤ width (atTime x i) ∧
        width (atTime x i) ≤ K+r+(6*q)^r-1) ∧
      (∀ d, 0 < d → d ≤ r → ¬R x (atTime x d)) := by
  have := width_pos.mpr positive
  obtain ⟨x,h,bad⟩ := band_of_budget (r:=r) reg tr wf start (Nat.le_refl _) (by omega)
  refine ⟨x,?_,bad⟩
  intro i hi
  obtain ⟨pos,lo,up⟩ := h i hi
  exact ⟨pos,lo,by omega⟩

/-- Corollary 9 as printed, with the exact inclusive upper endpoint.
The more generous constant covers B=0 and K=1 as well. -/
theorem corollary9 {q : Nat} {R : Rel} (reg : Presented q R)
    (tr : Trans R) (wf : WellFounded (Edge R)) {B r K : Nat}
    (horizon : 0 < r) (start : width B < K) :
    ∃ x, (∀ i, i ≤ r → B < atTime x i ∧ K ≤ width (atTime x i) ∧
        width (atTime x i) ≤ K+r+(160*q)^r-1) ∧
      (∀ d, 0 < d → d ≤ r → ¬R x (atTime x d)) := by
  have pos : 0 < q := by
    obtain ⟨_,D,_⟩ := reg
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) D.init.isLt
  have larger : (6*q)^r < (160*q)^r := Nat.pow_lt_pow_left (by omega) (by omega)
  obtain ⟨x,h,bad⟩ := band_of_budget (r:=r) reg tr wf start
    (Nat.le_of_lt larger) (by omega)
  refine ⟨x,?_,bad⟩
  intro i hi
  obtain ⟨good,lo,up⟩ := h i hi
  exact ⟨good,lo,by omega⟩

end SmallMachineRank
