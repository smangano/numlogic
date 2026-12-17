import DepthBudget
import DepthWindow
import SyncWitness

/-!
# Explicit upper bounds on coverage depth

The unconditional bound uses only integer arithmetic for the power gap.
A second interface allows a quantitative lower bound on the difference
between powers of two and powers of three to replace the integer bound.
-/

namespace SmallMachineRank.Depth
open CollatzDescent SmallMachineU.EnvelopeLower

def common (Q : ℕ) := 2*Q^2 + 1
def upper (Q : ℕ) := limit (common Q) (Nat.lcmUpto Q)

/-- The inequality is needed only on the side where the power of two
is larger. For each b it suffices to test the smallest such power. -/
def Gap (A K : ℕ) : Prop :=
  ∀ b d : ℕ, 0 < b → b ≤ A → 3^b < 2^d → 3^b ≤ K*(2^d-3^b)

/-- A usable near-power pair forces a miss above any fixed cutoff.
In particular the bound also works if the machine is stopped at 1. -/
theorem miss_of_runs {Q s e : ℕ}
    (he : 0 < e) (dvd : Nat.lcmUpto Q ∣ e)
    (lt : 2^s*2^e*2^e < 3^s)
    (close : (4*2^common Q)*3^s < (4*2^common Q+1)*(2^s*2^e*2^e)) (B : ℕ) :
    ∃ x, (∀ i ≤ s+e, B < iterate x i) ∧ x ≠ iterate x (s+e) ∧
      ∀ R : Rank, R.states ≤ Q → ¬ R.cmp x (iterate x (s+e)) := by
  obtain ⟨x,p,above,bx,by'⟩ := SyncCover.witness_of_runs (Nat.succ_pos _) he lt close B
  refine ⟨x,above,?_,?_⟩
  · intro eq
    have len := congrArg List.length (bx.symm.trans ((congrArg bits eq).trans by'))
    simp only [List.length_append,List.length_replicate] at len
    omega
  intro R le
  obtain ⟨⟨reader,ok⟩,wf,tr⟩ := R.ok
  have hx : 0 < x := (Nat.zero_le B).trans_lt (above 0 (Nat.zero_le _))
  have hy : 0 < iterate x (s+e) := (Nat.zero_le B).trans_lt (above _ le_rfl)
  apply Tail.rejects_quadratic reader ok wf tr _ he _ hx hy bx by'
  · exact Nat.le_succ_of_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2))
  · intro d pos cap
    exact dvd_trans (divides_lcm pos (cap.trans le)) dvd

/-- A concrete s,e can yield a much smaller cap than the universal formula. -/
theorem below_runs {Q s e r : ℕ}
    (he : 0 < e) (dvd : Nat.lcmUpto Q ∣ e)
    (lt : 2^s*2^e*2^e < 3^s)
    (close : (4*2^common Q)*3^s < (4*2^common Q+1)*(2^s*2^e*2^e))
    (cover : Can (per Q) r) : r < s+e := by
  obtain ⟨rs,budget,all⟩ := cover
  obtain ⟨x,h,ne,miss⟩ := miss_of_runs he dvd lt close 0
  apply Nat.lt_of_not_ge
  intro le
  obtain ⟨R,mem,accept⟩ := all x _ (h 0 (Nat.zero_le _)) (by omega) le ne
  exact miss R (budget R mem) accept

theorem cap {Q r : ℕ} (cover : Can (per Q) r) : r < upper Q := by
  obtain ⟨s,e,he,dvd,_,le,lt,close⟩ :=
    runs_dvd (common Q) _ (Nat.succ_pos _) (Nat.lcmUpto_pos Q)
  exact (below_runs he dvd lt close cover).trans_le le

theorem bounded (Q : ℕ) : BddAbove {r | Can (per Q) r} :=
  ⟨upper Q,fun _ h => (cap h).le⟩

/-- With a fixed budget the supremum really is the largest covered depth. -/
theorem attained {P : List Rank → Prop} {Q : ℕ}
    (zero : P []) (fits : ∀ rs, P rs → per Q rs) : Can P (depth P) := by
  have h : Set.Nonempty {r | Can P r} := by
    refine ⟨0,[],zero,?_⟩
    intro x t _ ht le
    omega
  have b : BddAbove {r | Can P r} := by
    refine ⟨upper Q,?_⟩
    rintro r ⟨rs,ok,c⟩
    exact (cap (Q := Q) (r := r) ⟨rs,fits rs ok,c⟩).le
  exact Nat.sSup_mem h b

theorem depth_per_upper (Q : ℕ) : depth (per Q) < upper Q :=
  cap (attained (Q := Q) (by simp [per]) (fun _ h => h))

theorem depth_gap_upper (Q K : ℕ) (g : Gap (bins (common Q) (Nat.lcmUpto Q)) K) :
    depth (per Q) < limitParam (common Q) (Nat.lcmUpto Q) K := by
  obtain ⟨s,e,he,dvd,_,le,lt,close⟩ :=
    runs_param (common Q) _ K (Nat.succ_pos _) (Nat.lcmUpto_pos Q) g
  exact (below_runs he dvd lt close
    (attained (Q := Q) (by simp [per]) (fun _ h => h))).trans_le le

theorem depth_total_le (Q : ℕ) : depth (total Q) ≤ depth (per Q) := by
  obtain ⟨rs,h,c⟩ := attained (P := total Q) (Q := Q) (by simp [total,cost])
    (fun _ => total_per)
  exact le_csSup (bounded Q) ⟨rs,total_per h,c⟩

theorem depth_pair_le (Q : ℕ) : depth (pair Q) ≤ depth (per Q) := by
  obtain ⟨rs,h,c⟩ := attained (P := pair Q) (Q := Q) (by simp [pair,per])
    (fun _ h => h.2)
  exact le_csSup (bounded Q) ⟨rs,h.2,c⟩

end SmallMachineRank.Depth
