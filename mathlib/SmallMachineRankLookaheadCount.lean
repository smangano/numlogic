import SmallMachineRankLookaheadSupport
import SmallMachineRankUpper

/-!
# Counting missed one-step drops of the lookahead order

Place ten odd ticks before any critical ballot word. The initial
surplus pays for three further arbitrary ticks. The extra input bit
specifies a positive seed of the desired width and leaves these
prescribed parities unchanged.
-/
namespace SmallMachineRank.Entropy.Lookahead
open SmallMachineRegular SmallMachineFiveArithmetic SmallMachineU.EnvelopeLower Low

/-- A seed and its successor must both be above the cutoff. -/
noncomputable def oneStep (Q : Rel) (cut n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2^n)).filter (fun x =>
    width x = n ∧ cut < x ∧ cut < rule false x ∧ ¬ Q x (rule false x))

@[simp] theorem mem_oneStep {Q : Rel} {cut n x : ℕ} :
    x ∈ oneStep Q cut n ↔ width x = n ∧ cut < x ∧ cut < rule false x ∧ ¬ Q x (rule false x) := by
  classical
  rw [oneStep,Finset.mem_filter,Finset.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have lt := value_bound (bits x)
  rwa [value_bits,bits_length,h.1] at lt

theorem oneStep_upper (cut n : ℕ) :
    (oneStep R cut n).card ≤ 5 * n.choose (threshold n) := by
  apply le_trans _ (numeric_failures 0 n)
  apply Finset.card_le_card
  intro x hx
  obtain ⟨size,pos,_,miss⟩ := mem_oneStep.mp hx
  have safe (j : ℕ) (hj : j ≤ n) : x ≤ Nat.repeat (rule false) j x :=
    Nat.le_of_not_gt (fun h => miss (immediate (size.symm ▸ hj) h))
  exact mem_failures.mpr ⟨size,fun j hj => Nat.lt_of_lt_of_le (by omega) (safe j hj),
    fun j _ hj => Nat.not_lt_of_le (safe j hj)⟩

private theorem protected_ticks {x m : ℕ} {w : List Bool}
    (par : parity x (m+10) = List.replicate 10 true ++ w)
    (rise : ∀ i ≤ m, 2^i ≤ 3^((w.take i).count true))
    (j : ℕ) (hj : j ≤ m+13) :
    x ≤ Nat.repeat (rule false) j x := by
  let t := min j (m+10)
  have pre := parity_take x (show t ≤ m+10 by unfold t; omega)
  rw [par,List.take_append,List.length_replicate,List.take_replicate] at pre
  have eq := congrArg (List.count true) pre.symm
  rw [parity_count,List.count_append,List.count_replicate,if_pos (by decide : (true == true) = true)] at eq
  have growth : 2^j ≤ 3^tailOdds x j := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 3)
      (tailOdds_mono x (show t ≤ j by unfold t; omega)))
    rw [eq]
    by_cases early : j ≤ 10
    · rw [show min t 10 = j by unfold t; omega]
      exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) j).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    rw [show min t 10 = 10 by unfold t; omega, Nat.pow_add]
    calc
      _ ≤ 2^(13+(t-10)) := Nat.pow_le_pow_right (by decide) (by unfold t; omega)
      _ = 2^13 * 2^(t-10) := Nat.pow_add _ _ _
      _ ≤ _ := Nat.mul_le_mul (by decide) (rise _ (by unfold t; omega))
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
  rw [tail_affine]
  exact (Nat.mul_le_mul_right x growth).trans (Nat.le_add_right _ _)

private theorem protected_miss {x : ℕ}
    (safe : ∀ j ≤ width x+2, x ≤ Nat.repeat (rule false) j x) :
    ¬R x (rule false x) := by
  obtain ⟨bound,hit,best⟩ := rank_spec x
  have at0 := best 0 (Nat.zero_le _)
  change (rank x).1 ≤ x ∧ (x = (rank x).1 → (rank x).2 ≤ 0) at at0
  have seed := safe _ (show (rank x).2 ≤ width x+2 by omega)
  rw [hit] at seed
  have time := at0.2 (by omega)
  obtain ⟨lim,eq,_⟩ := rank_spec (rule false x)
  have := (collatz_unit x).1
  have next := safe (1+(rank (rule false x)).2) (by omega)
  rw [repeat_add] at next
  change x ≤ Nat.repeat (rule false) (rank (rule false x)).2 (rule false x) at next
  rw [eq] at next
  rw [R,Prod.lex_def]
  omega

private theorem lift_width {k a : ℕ} (small : k < 2^a) :
    width (k + 2^a*1) = a+1 := by
  rw [Nat.add_comm,Nat.mul_comm _ 1,width_plus (by decide) small,
    (width_one (by decide : 0 < 1)).mpr rfl,Nat.add_comm]

private theorem lift_parity {k a : ℕ} {w : List Bool} (e : parity k a = w) :
    parity (k+2^a*1) a = w := (append_high _ _ _).trans e

private theorem witness {cut m x : ℕ} {w : List Bool} (hc : width cut ≤ m)
    (size : width x = m+11)
    (par : parity x (m+10) = List.replicate 10 true ++ w)
    (rise : ∀ i ≤ m, 2^i ≤ 3^((w.take i).count true)) :
    x ∈ oneStep R cut (m+11) ∧ (parity x (m+10)).drop 10 = w := by
  have pos : cut < x := by
    by_contra! h
    have := width_mono h
    omega
  have safe := protected_ticks par rise
  have step : x ≤ rule false x := safe 1 (by omega)
  refine ⟨mem_oneStep.mpr ⟨size,pos,pos.trans_le step,
    protected_miss (fun j hj => safe j (by omega))⟩,?_⟩
  simp [par]

/-- Every critical ballot word supplies a distinct missed one-step
comparison at width m+11. -/
theorem oneStep_lower {cut m : ℕ} (hm : 0 < m) (hc : width cut ≤ m) :
    m.choose (threshold m) ≤ m * (oneStep R cut (m+11)).card := by
  obtain ⟨S,many,good⟩ := ballot m (threshold m) hm (threshold_le m) (threshold_pow m)
  refine many.trans (Nat.mul_le_mul_left m ?_)
  apply Finset.card_le_card_of_surjOn (fun x => (parity x (m+10)).drop 10)
  intro w hw
  obtain ⟨len,_,rise⟩ := good w hw
  obtain ⟨k,small,eq⟩ := realize_word (List.replicate 10 true ++ w)
  rw [List.length_append,List.length_replicate,len,Nat.add_comm 10] at small eq
  exact ⟨_,witness hc (lift_width small) (lift_parity eq) rise⟩

/-- The lower bound expressed with the binomial coefficient at the
actual seed width. The loss is at most a constant times the width. -/
theorem oneStep_count {cut n : ℕ} (hn : 11 < n) (hc : width cut + 11 ≤ n) :
    n.choose (threshold n) ≤ 3^11*n*(oneStep R cut n).card ∧
      (oneStep R cut n).card ≤ 5*n.choose (threshold n) := by
  refine ⟨?_,oneStep_upper cut n⟩
  have h := oneStep_lower (cut:=cut) (m:=n-11) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h
  have bound := choose_bound (show n-11 ≤ n by omega)
  rw [show n-(n-11) = 11 by omega] at bound
  rw [Nat.mul_assoc]
  exact bound.trans (Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_right _ (by omega))))

end SmallMachineRank.Entropy.Lookahead
