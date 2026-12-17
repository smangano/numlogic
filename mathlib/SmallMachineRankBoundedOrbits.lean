import SmallMachineRankSurvivorFibers
import SmallMachineRankLookaheadWindow

/-!
# Width control along a prescribed parity word

A bound on the multiplicative factor of every prefix controls the
widths at which a scan budget is recomputed. Allow one extra bit for
the affine error and one for the tick after the prescribed word.
-/
namespace SmallMachineRank.Entropy
open SmallMachineRegular SmallMachineFiveArithmetic SmallMachineU.EnvelopeLower Low

/-- Numerical survivors whose first n iterates gain at most D bits. -/
noncomputable def confined (cut n K D : ℕ) : Finset ℕ := by
  classical
  exact (survivors cut n K).filter (fun x =>
    ∀ i ≤ n, width (Nat.repeat (rule false) i x) ≤ n+D)

@[simp] theorem mem_confined {cut n K D x : ℕ} :
    x ∈ confined cut n K D ↔ x ∈ survivors cut n K ∧
      ∀ i ≤ n, width (Nat.repeat (rule false) i x) ≤ n+D := by
  classical
  exact Finset.mem_filter

private theorem bounded_prefix {cut n K B x i : ℕ}
    (safe : x ∈ survivors cut n K) (long : n ≤ K) (early : i ≤ n)
    (cap : 3^tailOdds x i ≤ 2^(i+B)) :
    width (Nat.repeat (rule false) i x) ≤ n+B+1 := by
  have small := Finset.mem_range.mp (Finset.mem_filter.mp safe).1
  have hx : x ∈ survivors cut n (n + (K-n)) := by rwa [Nat.add_sub_of_le long]
  have lim : x+i < 2^(n+1) := by
    rw [Nat.pow_succ]
    have := Nat.lt_two_pow_self (n:=n)
    omega
  have lt : Nat.repeat (rule false) i x < 2^(n+B+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    calc
      _ ≤ 3^tailOdds x i * (x+i) := (survivor_affine hx i early).2
      _ ≤ 2^(i+B) * (x+i) := Nat.mul_le_mul_right _ cap
      _ < 2^(i+B) * 2^(n+1) := Nat.mul_lt_mul_of_pos_left lim (Nat.two_pow_pos _)
      _ = 2^i * 2^(n+B+1) := by
        rw [← Nat.pow_add,← Nat.pow_add,show i+B+(n+1) = i+(n+B+1) by omega]
  have := width_mono (show Nat.repeat (rule false) i x ≤ 2^(n+B+1)-1 by omega)
  rwa [SmallMachineU.mersenne_width_input] at this

/-- Prescribe n parities and set the top input bit. The last guaranteed
factor covers all ticks through K even if they only halve the state. -/
theorem confined_count {cut n K B : ℕ} (hc : width cut ≤ n) (long : n+1 ≤ K)
    (W : Finset (List Bool))
    (good : ∀ w ∈ W, w.length = n ∧ 2^K ≤ 3^(w.count true) ∧
      (∀ i ≤ n, 2^i ≤ 3^((w.take i).count true)) ∧
      (∀ i ≤ n, 3^((w.take i).count true) ≤ 2^(i+B))) :
    W.card ≤ (confined cut (n+1) K (B+2)).card := by
  apply Finset.card_le_card_of_surjOn (fun x => parity x n)
  intro w hw
  obtain ⟨len,pay,rise,cap⟩ := good w hw
  obtain ⟨k,small,eq⟩ := realize_word w
  rw [len] at small eq
  let x := k + 2^n * 1
  have size : width x = n+1 := by
    unfold x
    rw [Nat.add_comm,Nat.mul_comm _ 1,width_plus (by decide) small,
      (width_one (by decide : 0 < 1)).mpr rfl,Nat.add_comm]
  have pos : cut < x := by
    by_contra! h
    have := width_mono h
    omega
  have par : parity x n = w := (append_high _ _ _).trans eq
  have cnt (i : ℕ) (hi : i ≤ n) : tailOdds x i = (w.take i).count true := by
    rw [← parity_count,← parity_take x hi,par]
  have safe : x ∈ survivors cut (n+1) K := by
    refine mem_survivors.mpr ⟨size,pos,?_⟩
    intro j hj
    have factor : 2^j ≤ 3^tailOdds x j := by
      by_cases pre : j ≤ n
      · rw [cnt j pre]
        exact rise j pre
      have count : w.count true ≤ tailOdds x j := by
        rw [← par,parity_count]
        exact tailOdds_mono x (by omega)
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans
        (pay.trans (Nat.pow_le_pow_right (by decide) count))
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
    rw [tail_affine]
    exact (Nat.mul_le_mul_right x factor).trans (Nat.le_add_right _ _)
  refine ⟨x,mem_confined.mpr ⟨safe,?_⟩,par⟩
  have pre (i : ℕ) (hi : i ≤ n) : width (Nat.repeat (rule false) i x) ≤ n+1+B+1 :=
    bounded_prefix safe long (by omega) (by rw [cnt i hi]; exact cap i hi)
  intro i hi
  by_cases early : i ≤ n
  · exact (pre i early).trans (by omega)
  rw [show i = n+1 by omega,Nat.repeat]
  exact (collatz_unit _).1.trans ((Nat.succ_le_succ (pre n le_rfl)).trans (by omega))

/-- A monotone scan never inspects past K on these orbits. -/
theorem confined_miss {cut n K D : ℕ} {b : ℕ → ℕ} (mono : Monotone b)
    (room : n + b (n+D) ≤ K) :
    confined cut n K D ⊆ failures (Lookahead.order b) cut n := by
  intro x hx
  obtain ⟨surv,lim⟩ := mem_confined.mp hx
  obtain ⟨size,pos,safe⟩ := mem_survivors.mp surv
  exact Lookahead.window_miss size pos (fun i hi => mono (lim i hi))
    (fun j hj => safe j (hj.trans room))

end SmallMachineRank.Entropy
