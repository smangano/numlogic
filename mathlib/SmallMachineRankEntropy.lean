import SmallMachineRankAssemble
import SmallMachineRankCoverage
import SmallMachineRankGeometric
import SmallMachineRankPolynomial
import SmallMachineRankStateBudget
import SmallMachineRankUpper

/-!
# Sharp failure counts for low-aligned synchronous orders

The comparison is with the binomial coefficient at the first weight for
which the multiplier reaches 1. The lower bound holds somewhere in every
sufficiently late band of constant width, with polynomial loss. Numerical
order gives the matching upper bound at every width. Neither statement
assumes Collatz convergence.
-/
namespace SmallMachineRank.Entropy

open SmallMachineRegular SmallMachineU.EnvelopeLower SmallMachineFiveArithmetic Low

private theorem eventual_room (C : ℕ) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 2 ≤ T ∧ C*(Nat.log 2 T+1) < T := by
  have square (k : ℕ) (hk : 4 ≤ k) : k*k ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have big := Nat.mul_le_mul_right k (show 3 ≤ k by omega)
      rw [Nat.pow_succ, Nat.succ_mul, Nat.mul_succ]
      omega
  refine ⟨2^(2*C+5), ?_⟩
  intro T ht
  have low : 2 ≤ T :=
    (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ 2*C+5 by omega)).trans ht
  refine ⟨low,?_⟩
  let k := Nat.log 2 T
  have h : 2*C+5 ≤ k := Nat.le_log_of_pow_le (by decide) ht
  have room := (square k (by omega)).trans (Nat.pow_log_le_self 2 (by omega : T ≠ 0))
  have step := Nat.mul_le_mul_right k h
  change C*(k+1) < T
  rw [Nat.mul_succ]
  rw [Nat.add_mul,Nat.mul_assoc] at step
  omega

private theorem late_budget (B K₀ t₀ T t : ℕ) (ht : t+1 ≤ 2*T) :
    2^(B+5)*(t+1)^2 ≤ 2^((K₀+B+t₀+12)*(Nat.log 2 T+1)) := by
  let k := Nat.log 2 T
  have a : T < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) T
  have b : t+1 ≤ 2^(k+2) := by rw [Nat.pow_succ]; omega
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 2)).trans ?_
  rw [← Nat.pow_mul,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h := Nat.mul_le_mul_right k (show 2 ≤ K₀+B+t₀+12 by omega)
  change B+5+(k+2)*2 ≤ (K₀+B+t₀+12)*(k+1)
  rw [Nat.mul_succ (K₀+B+t₀+12) k]
  omega

/-- Every fixed, globally sound low-aligned reader leaves exponentially many
failures in each sufficiently late band. The constants can depend on the
reader and cutoff. -/
theorem lower : FixedReaderBound := by
  intro q D R ok tr wf cut
  obtain ⟨u,B,hu,_,make⟩ := assemble D ok wf tr cut
  let J := stride (Guard.block u q).length
  have jp : 0 < J := by
    apply stride_pos
    obtain ⟨v,e⟩ := List.getLast?_eq_some_iff.mp hu
    simp [Guard.block,e]
  obtain ⟨t₀,K₀,early,pay⟩ := budget (4*J) B (Nat.mul_pos (by decide) jp)
  let A := K₀+B+t₀+12
  obtain ⟨d,reduce⟩ := polynomial_loss J A B t₀
  obtain ⟨T₀,room⟩ := eventual_room (100*(J*A+(B+t₀+width cut+1)))
  refine ⟨B+2*t₀,d,T₀,?_⟩
  intro T ht
  obtain ⟨two,big⟩ := room T ht
  let K := A*(Nat.log 2 T+1)
  let L := J*K
  let W := 16*(L+B+t₀+1)
  let N := T+t₀-L
  have wide : 100*(L+(B+t₀+width cut+1)) < T := by
    rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc J] at big
    have more := Nat.le_mul_of_pos_right (B+t₀+width cut+1) (Nat.succ_pos (Nat.log 2 T))
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 100 (Nat.add_le_add_left more L)) big
  have ak : A ≤ K := Nat.le_mul_of_pos_right A (Nat.succ_pos _)
  have kl : K ≤ L := Nat.le_mul_of_pos_left K jp
  have base : N+L = T+t₀ := by unfold N; omega
  have late := late_budget B K₀ t₀ T (N+L+B+2*t₀) (by omega)
  have cost := pay (N+L+B+2*t₀) K (by unfold A at ak; omega) late
  have win : Windows u q N L B t₀ := cover (K:=K) hu (by omega) (le_refl L) cost
  obtain ⟨m,n,lo,hi,start,stop,count⟩ := make N L t₀ W early rfl
    (by unfold W; omega) (by omega) win
  have tn : T ≤ n := by omega
  refine ⟨n,tn,by omega,?_⟩
  exact reduce N L W T n m _ two tn rfl rfl lo hi start stop (by unfold A at ak; omega) count


/-- Uniformly in a prescribed state budget, even a one-sided simulation of
all claimed drops on the orbit pairs needs a larger reader to beat the
binomial count throughout a band. -/
theorem memory (qMax cut : ℕ) :
    ∃ C d T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ Q : Rel,
      (∀ n : ℕ, T ≤ n → n ≤ T+C →
        n^d * (failures Q cut n).card < n.choose (threshold n)) →
      ∀ q : ℕ, ∀ D : DFA Bool q, ∀ R : Rel,
      (∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y)) →
      Trans R → WellFounded (Edge R) → SupportedOnBand Q R T C → qMax < q :=
  exceeds_budget lower qMax cut

/-- At coefficient one there is an actual n-tick failure in every
sufficiently late band for every fixed order. -/
theorem linear_wait {R : Rel} (reg : Regular R) (tr : Trans R)
    (wf : WellFounded (Edge R)) (cut : ℕ) :
    ∃ C T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∃ n : ℕ, T ≤ n ∧ n ≤ T+C ∧
      ∃ z : ℕ, width z = n ∧ (∀ t, t ≤ n → cut < Nat.repeat (rule false) t z) ∧
        ∀ t, 0 < t → t ≤ n → ¬R z (Nat.repeat (rule false) t z) := by
  obtain ⟨q,D,ok⟩ := reg
  obtain ⟨C,d,T₀,many⟩ := lower q D R ok tr wf cut
  refine ⟨C,T₀,?_⟩
  intro T ht
  obtain ⟨n,lo,hi,count⟩ := many T ht
  have pos := Nat.lt_of_lt_of_le (Nat.choose_pos (threshold_le n)) count
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left pos)
  exact ⟨n,lo,hi,z,mem_failures.mp hz⟩

end SmallMachineRank.Entropy
