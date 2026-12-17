import SmallMachineRankSurvivorFibers

/-!
# A finite width test for injectivity before descent

At tick i, any collision at width greater than i+2 translates down
to one at width i+2. Translate both seeds by the same multiple of
2^i so the smaller one lies in the first half of its new width.
-/
namespace SmallMachineRank.Entropy
open SmallMachineRegular SmallMachineFiveArithmetic SmallMachineU.EnvelopeLower Low

private theorem affine_data {a x i : ℕ} (par : parity a i = parity x i) (j : ℕ) (hj : j ≤ i) :
    tailOdds a j = tailOdds x j ∧ tailError a j = tailError x j := by
  have odds (k : ℕ) (hk : k ≤ i) : tailOdds a k = tailOdds x k := by
    rw [← parity_count,← parity_count,← parity_take a hk,← parity_take x hk,par]
  refine ⟨odds j hj,?_⟩
  induction j with
  | zero => rfl
  | succ j ih =>
    have eq := odds (j+1) hj
    rw [tailOdds,tailOdds,odds j (by omega)] at eq
    rw [tailError,tailError,ih (by omega),Nat.add_left_cancel eq]

private theorem lower_survivor {a x i n : ℕ} (par : parity a i = parity x i)
    (le : a ≤ x) (size : width a = i+2) (pos : 1 < a) (hx : x ∈ survivors 1 n i) :
    a ∈ survivors 1 (i+2) i := by
  refine mem_survivors.mpr ⟨size,pos,?_⟩
  intro j hj
  obtain ⟨odds,err⟩ := affine_data par j hj
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
  rw [tail_affine,odds,err]
  rcases le_total (2^j) (3^tailOdds x j) with h|h
  · exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_right _ _)
  have up := Nat.mul_le_mul_left (2^j) ((mem_survivors.mp hx).2.2 j hj)
  rw [tail_affine] at up
  have t := Nat.mul_le_mul_right (x-a) h
  rw [Nat.mul_sub,Nat.mul_sub] at t
  have := Nat.mul_le_mul_left (2^j) le
  omega

/-- The finite premise covers widths through i+2 and only tests
survival through i. In particular, a check through width 32 suffices
for each fixed positive tick through 30 at all widths n ≥ i. -/
theorem collision_transfer {i : ℕ}
    (finite : ∀ m, i ≤ m → m ≤ i+2 → Set.InjOn (Nat.repeat (rule false) i)
      (↑(survivors 1 m i) : Set ℕ)) (n : ℕ) (hi : i ≤ n) :
    Set.InjOn (Nat.repeat (rule false) i) (↑(survivors 1 n i) : Set ℕ) := by
  by_cases small : n ≤ i+2
  · exact finite n hi small
  intro x hx z hz same
  change x ∈ survivors 1 n i at hx
  change z ∈ survivors 1 n i at hz
  wlog le : x ≤ z generalizing x z
  · exact (this same.symm hz hx (by omega)).symm
  obtain ⟨odds,_,gap⟩ := survivor_collision_gap hx hz hi same
  have large : 2^(i+2) ≤ x := by
    by_contra! h
    have h' := width_mono (show x ≤ 2^(i+2)-1 by omega)
    rw [SmallMachineU.mersenne_width_input,(mem_survivors.mp hx).1] at h'
    omega
  let a := 2^(i+1) + x % 2^i
  let b := a + (z-x)
  have rem := Nat.mod_lt x (Nat.two_pow_pos i)
  have two := Nat.lt_two_pow_self (n:=i)
  have room : x % 2^i + (z-x) < 2^(i+1) := by rw [Nat.pow_succ]; omega
  have len (c : ℕ) (hc : c < 2^(i+1)) : width (2^(i+1)+c) = i+2 := by
    rw [← Nat.one_mul (2^(i+1)),width_plus (by decide) hc,
      (width_one (by decide : 0 < 1)).mpr rfl]
    omega
  have wa : width a = i+2 := len _ (by omega)
  have wb : width b = i+2 := by unfold b a; rw [Nat.add_assoc]; exact len _ room
  have pa : parity a i = parity x i := by
    apply (parity_iff _ _ _).mpr
    unfold a
    rw [Nat.pow_succ,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_mod]
  have pb : parity b i = parity z i := by
    apply (parity_iff _ _ _).mpr
    unfold b
    rw [Nat.add_mod,(parity_iff _ _ _).mp pa,← Nat.add_mod,Nat.add_sub_of_le le]
  have ax : a ≤ x := by
    unfold a
    rw [Nat.pow_succ,Nat.pow_succ] at large
    rw [Nat.pow_succ]
    omega
  have ap : 1 < a := by unfold a; rw [Nat.pow_succ]; omega
  have ha := lower_survivor pa ax wa ap hx
  have hb := lower_survivor pb (by unfold b; omega) wb (by unfold b; omega) hz
  have ab : a = b := by
    apply finite (i+2) (by omega) le_rfl ha hb
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i)
    have e := congrArg (fun v => 2^i*v) same
    change 2^i * Nat.repeat (rule false) i x = 2^i * Nat.repeat (rule false) i z at e
    rw [tail_affine,tail_affine,odds] at e
    obtain ⟨oa,ea⟩ := affine_data pa i le_rfl
    obtain ⟨ob,eb⟩ := affine_data pb i le_rfl
    rw [tail_affine,tail_affine,oa,ob,ea,eb,odds]
    have h := congrArg (fun v => 3^tailOdds z i*v) (show a+z = b+x by unfold b; omega)
    simp only [Nat.mul_add] at h
    omega
  unfold b at ab
  omega

end SmallMachineRank.Entropy
