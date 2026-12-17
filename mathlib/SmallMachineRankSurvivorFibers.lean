import SmallMachineRankSublinear

/-!
# Preimages of a common endpoint before first descent

At fixed time i through the input width, surviving seeds with a common
endpoint have the same odd count. The accumulated additive contribution
then puts their starting values in an interval of length at most i.
-/
namespace SmallMachineRank.Entropy
open SmallMachineRegular SmallMachineFiveArithmetic Low

private theorem lower_size {x n : ℕ} (pos : 0 < x) (size : width x = n) :
    n ≤ x ∧ 2^n ≤ 2*x := by
  have np := width_pos.mpr pos
  have lo : 2^(n-1) ≤ x := by
    by_contra! small
    have le := width_mono (show x ≤ 2^(n-1)-1 by omega)
    rw [SmallMachineU.mersenne_width_input] at le
    omega
  have := Nat.lt_two_pow_self (n:=n-1)
  refine ⟨by omega,?_⟩
  calc
    2^n = 2*2^(n-1) := by rw [← Nat.pow_succ',show (n-1).succ = n by omega]
    _ ≤ 2*x := Nat.mul_le_mul_left _ lo

/-- An odd tick adds 2^i to the error numerator at time i. As long as
the orbit has stayed above x, the current denominator is at most three
times the multiplicative numerator. Each tick therefore costs at most
one unit of error measured in starting values. -/
private theorem survivor_error {cut n K x : ℕ} (safe : x ∈ survivors cut n K)
    (i : ℕ) (hi : i ≤ n) (hk : i ≤ K) : tailError x i ≤ 3^tailOdds x i * i := by
  obtain ⟨size,hc,surv⟩ := mem_survivors.mp safe
  have pos : 0 < x := by omega
  have nx := (lower_size pos size).1
  induction i with
  | zero => simp [tailError]
  | succ i ih =>
    have err := ih (by omega) (by omega)
    have denom : 2^i ≤ 3 * 3^tailOdds x i := by
      apply Nat.le_of_mul_le_mul_right _ pos
      calc
        _ ≤ 2^i * Nat.repeat (rule false) i x :=
          Nat.mul_le_mul_left _ (surv i (by omega))
        _ = 3^tailOdds x i * x + tailError x i := tail_affine x i
        _ ≤ 3^tailOdds x i * (x + i) := by rw [Nat.mul_add]; omega
        _ ≤ 3^tailOdds x i * (3*x) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by rw [Nat.mul_left_comm, Nat.mul_assoc]
    rw [tailError,tailOdds]
    rcases Nat.mod_two_eq_zero_or_one (Nat.repeat (rule false) i x) with h|h
    · rw [if_pos h,h,Nat.add_zero,Nat.mul_succ]
      omega
    · rw [if_neg (by omega),h,Nat.pow_succ',Nat.mul_succ,Nat.mul_assoc]
      omega

/-- Clearing the denominator of the shortcut iterate leaves an
uncertainty of at most i in the initial seed. -/
theorem prefix_affine {cut n K x : ℕ} (safe : x ∈ survivors cut n K)
    (i : ℕ) (hi : i ≤ n) (hk : i ≤ K) :
    3^tailOdds x i * x ≤ 2^i * Nat.repeat (rule false) i x ∧
    2^i * Nat.repeat (rule false) i x ≤ 3^tailOdds x i * (x+i) := by
  rw [tail_affine,Nat.mul_add]
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left (survivor_error safe i hi hk) _⟩

theorem survivor_affine {cut n t x : ℕ} (safe : x ∈ survivors cut n (n+t))
    (i : ℕ) (hi : i ≤ n) :
    3^tailOdds x i * x ≤ 2^i * Nat.repeat (rule false) i x ∧
    2^i * Nat.repeat (rule false) i x ≤ 3^tailOdds x i * (x+i) :=
  prefix_affine safe i hi (by omega)

private theorem odds_le {cut n K x z i : ℕ}
    (hx : x ∈ survivors cut n K) (hz : z ∈ survivors cut n K) (hi : i ≤ n) (hk : i ≤ K)
    (same : Nat.repeat (rule false) i x = Nat.repeat (rule false) i z) :
    tailOdds x i ≤ tailOdds z i := by
  have small := Finset.mem_range.mp (Finset.mem_filter.mp hz).1
  obtain ⟨size,hc,_⟩ := mem_survivors.mp hx
  obtain ⟨nx,big⟩ := lower_size (by omega : 0 < x) size
  by_contra! lt
  have wrong : 3^tailOdds z i * (z+i) < 3^tailOdds x i * x := by
    calc
      _ < 3^tailOdds z i * (3*x) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
      _ = 3^(tailOdds z i+1) * x := by rw [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) lt)
  have lo := (prefix_affine hx i hi hk).1
  rw [same] at lo
  exact (Nat.not_lt_of_le (lo.trans (prefix_affine hz i hi hk).2)) wrong

/-- For a collision search, require survival only through the tick
being compared. This justifies a window of the preceding i seeds. -/
theorem survivor_collision_gap {cut n x z i : ℕ}
    (hx : x ∈ survivors cut n i) (hz : z ∈ survivors cut n i) (hi : i ≤ n)
    (same : Nat.repeat (rule false) i x = Nat.repeat (rule false) i z) :
    tailOdds x i = tailOdds z i ∧ x ≤ z+i ∧ z ≤ x+i := by
  have eq := Nat.le_antisymm (odds_le hx hz hi le_rfl same) (odds_le hz hx hi le_rfl same.symm)
  obtain ⟨lo,up⟩ := prefix_affine hx i hi le_rfl
  obtain ⟨lo',up'⟩ := prefix_affine hz i hi le_rfl
  rw [same,eq] at lo up
  exact ⟨eq,Nat.le_of_mul_le_mul_left (lo.trans up') (by positivity),
    Nat.le_of_mul_le_mul_left (lo'.trans up) (by positivity)⟩

/-- Two different odd counts cost a factor of at least three, which
cannot fit between the smallest seed and the largest seed plus i. -/
theorem survivor_odds_eq {cut n t x z i : ℕ}
    (hx : x ∈ survivors cut n (n+t)) (hz : z ∈ survivors cut n (n+t)) (hi : i ≤ n)
    (same : Nat.repeat (rule false) i x = Nat.repeat (rule false) i z) :
    tailOdds x i = tailOdds z i :=
  Nat.le_antisymm (odds_le hx hz hi (by omega) same) (odds_le hz hx hi (by omega) same.symm)

/-- Given the time, endpoint and odd count, rounding down the
inverse multiplicative estimate overstates the true seed by at most i. -/
private def estimate (i x : ℕ) : ℕ :=
  2^i * Nat.repeat (rule false) i x / 3^tailOdds x i

private theorem estimate_bounds {cut n t x : ℕ} (hx : x ∈ survivors cut n (n+t))
    (i : ℕ) (hi : i ≤ n) : x ≤ estimate i x ∧ estimate i x ≤ x+i := by
  obtain ⟨lo,up⟩ := survivor_affine hx i hi
  rw [Nat.mul_comm] at lo
  exact ⟨(Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 3))).mpr lo,
    Nat.div_le_of_le_mul up⟩

/-- At a fixed tick, record the endpoint and the correction to the
inverse estimate. This recovers the entire starting integer. -/
theorem survivor_tick_bound {cut t : ℕ} (X Y : Finset ℕ) (n i : ℕ) (hi : i ≤ n)
    (safe : X ⊆ survivors cut n (n+t))
    (hit : ∀ x ∈ X, Nat.repeat (rule false) i x ∈ Y) :
    X.card ≤ (i+1)*Y.card := by
  let key := fun x => (estimate i x - x, Nat.repeat (rule false) i x)
  have maps : Set.MapsTo key (↑X : Set ℕ) ↑(Finset.range (i+1) ×ˢ Y) := by
    intro x hx
    have bounds := estimate_bounds (safe hx) i hi
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (show estimate i x - x < i + 1 by omega),hit x hx⟩
  have inj : Set.InjOn key (↑X : Set ℕ) := by
    intro x hx z hz eq
    obtain ⟨diff,same⟩ := Prod.mk.inj eq
    have val : estimate i x = estimate i z := by
      unfold estimate
      rw [same,survivor_odds_eq (safe hx) (safe hz) hi same]
    have left := (estimate_bounds (safe hx) i hi).1
    have right := (estimate_bounds (safe hz) i hi).1
    omega
  have h := Finset.card_le_card_of_injOn key maps inj
  rwa [Finset.card_product,Finset.card_range] at h

/-- Surviving seeds may hit their targets at different times. Taking
the union over all allowed ticks costs only a second linear factor. -/
theorem survivor_hits_bound {cut t : ℕ} (X Y : Finset ℕ) (n : ℕ)
    (safe : X ⊆ survivors cut n (n+t))
    (hit : ∀ x ∈ X, ∃ i ≤ n, Nat.repeat (rule false) i x ∈ Y) :
    X.card ≤ (n+1)^2 * Y.card := by
  let bucket := fun i => X.filter (fun x => Nat.repeat (rule false) i x ∈ Y)
  have cover : X ⊆ (Finset.range (n+1)).biUnion bucket := by
    intro x hx
    obtain ⟨i,hi,hy⟩ := hit x hx
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hx,hy⟩⟩
  calc
    _ ≤ ((Finset.range (n+1)).biUnion bucket).card := Finset.card_le_card cover
    _ ≤ (Finset.range (n+1)).card * ((n+1)*Y.card) := by
      apply Finset.card_biUnion_le_card_mul
      intro i hi
      have le := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have sub : bucket i ⊆ survivors cut n (n+t) :=
        (Finset.filter_subset _ _).trans safe
      exact (survivor_tick_bound (bucket i) Y n i le sub
        (fun _ h => (Finset.mem_filter.mp h).2)).trans
          (Nat.mul_le_mul_right _ (Nat.succ_le_succ le))
    _ = _ := by rw [Finset.card_range,Nat.pow_two,Nat.mul_assoc]

end SmallMachineRank.Entropy
