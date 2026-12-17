import SmallMachineRankLookaheadCount

/-!
# A positive fraction of missed one-tick drops in bounded bands

Prescribe arbitrary parity words after the halving block used to force
the lookahead drops. Once some reader misses a step, the time and the
new seed suffice to recover the arbitrary word. This leaves a fixed
factor in the count, independent of the word length.
-/
namespace SmallMachineRank.Entropy.Lookahead
open SmallMachineRegular SmallMachineFiveArithmetic SmallMachineU.EnvelopeLower Low
open Finset

private theorem missed_step {S : Rel} (tr : Trans S) {a x cut t : ℕ}
    (big : 3*a < width x) (large : t+width cut ≤ a) (ht : 0 < t)
    (steps : ∀ i ≤ a, R (Nat.repeat (rule false) i x) (Nat.repeat (rule false) (i+1) x))
    (miss : ¬S x (Nat.repeat (rule false) t x)) :
    ∃ i < t, let z := Nat.repeat (rule false) i x
             z ∈ oneStep S cut (width z) \ oneStep R cut (width z) := by
  let f := fun i => Nat.repeat (rule false) i x
  have above (i : ℕ) (hi : i ≤ t) : cut < f i := by
    by_contra! le
    have := width_mono le
    have h := width_floor collatz_unit x i
    unfold f at this
    omega
  have pos (i : ℕ) (hi : i ≤ t) : 0 < f i := Nat.lt_of_le_of_lt (Nat.zero_le _) (above i hi)
  by_contra! no
  have each (i : ℕ) (hi : i < t) : S (f i) (f (i+1)) := by
    by_contra neg
    apply no i hi
    apply mem_sdiff.mpr
    refine ⟨mem_oneStep.mpr ⟨rfl,above i hi.le,above (i+1) hi,neg⟩,?_⟩
    intro h
    exact (mem_oneStep.mp h).2.2.2 (steps i (by omega))
  have all (i : ℕ) (hi : i ≤ t) (pi : 0 < i) : S x (f i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases h : i = 0
      · subst i; exact each 0 hi
      exact tr _ _ _ (pos 0 (by omega)) (pos i (by omega)) (pos (i+1) hi)
        (ih (by omega) (by omega)) (each i hi)
  exact miss (all t le_rfl ht)

/-- At some width in every band, a fixed positive fraction of all
seeds witness a lookahead drop missed by the given reader. -/
theorem missed_density {S : Rel} (reg : Regular S) (tr : Trans S)
    (wf : WellFounded (Edge S)) (cut : ℕ) :
    ∃ C D : ℕ, ∀ r : ℕ, ∃ n : ℕ, r ≤ n ∧ n ≤ r+C ∧
      2^n ≤ D * (oneStep S cut n \ oneStep R cut n).card := by
  obtain ⟨q,D,ok⟩ := reg
  obtain ⟨u,hu,B,_,family⟩ := right_family D ok wf
  let L := stride (Guard.block u q).length * (B+4)
  let t := 4*L + 32*(B+1)
  obtain ⟨V,c,j,lo,_,hc,small,_,early,hit,_,hx,correct⟩ := family (t+width cut)
  let a := V+u.length
  let X := (value u+1)*2^V-c
  have gain : 2^(t+L) ≤ 3^tailOdds X t := by
    apply Nat.le_trans _ (initial_gain (H:=value u + 1) (by omega) hc small hit
      (by unfold t; omega : 32*(j+1) ≤ t) (by omega))
    exact Nat.pow_le_pow_right (by decide) (by unfold t; omega)
  let C := 3*a+1+L+B+t
  refine ⟨C,2^C*((C+1)*t),?_⟩
  intro r
  let band := Icc r (r+C)
  let read := fun p : ℕ × ℕ => (parity p.2 (3*a+1+r-p.1)).drop (3*a+1-p.1)
  let diff := fun n => oneStep S cut n \ oneStep R cut n
  let bucket := fun n => (range t ×ˢ diff n).image read
  have large : t+width cut ≤ a := by unfold a; omega
  have cover : Basin.words r ⊆ band.biUnion bucket := by
    intro w hw
    obtain ⟨x,big,upper,word,steps,miss⟩ := build_word (a:=a) (X:=X) (q:=q) (B:=B)
      hu hx correct (by omega) rfl gain w (Basin.mem_words.mp hw)
    obtain ⟨i,ii,bad⟩ := missed_step tr (x:=x) (by omega) large (by unfold t; omega) steps miss
    let z := Nat.repeat (rule false) i x
    have low : width x ≤ width z + i := width_floor collatz_unit x i
    have high : width z ≤ width x + i := width_ceiling collatz_unit x i
    have in_band : width z ∈ band := mem_Icc.mpr ⟨by omega,by unfold C; omega⟩
    apply mem_biUnion.mpr
    refine ⟨width z,in_band,mem_image.mpr ⟨(i,z),
      mem_product.mpr ⟨mem_range.mpr ii,bad⟩,?_⟩⟩
    exact (parity_shift x (i:=i) (a:=3*a+1) (N:=3*a+1+r) (by omega) (by omega)).trans word
  have nonempty : band.Nonempty := ⟨r,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨n,hn,best⟩ := exists_max_image band (fun n => (diff n).card) nonempty
  obtain ⟨low,high⟩ := mem_Icc.mp hn
  refine ⟨n,low,high,?_⟩
  have count : 2^r ≤ (C+1)*t*(diff n).card := by
    have size : band.card = C+1 := by rw [Nat.card_Icc]; omega
    rw [← size,Nat.mul_assoc,← Basin.card_words]
    apply (card_le_card cover).trans
    apply card_biUnion_le_card_mul
    intro k hk
    apply card_image_le.trans
    rw [card_product,card_range]
    exact Nat.mul_le_mul_left _ (best k hk)
  rw [Nat.mul_assoc]
  apply Nat.le_trans _ (Nat.mul_le_mul_left (2^C) count)
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem oneStep_density {S : Rel} (reg : Regular S) (tr : Trans S)
    (wf : WellFounded (Edge S)) (cut : ℕ) :
    ∃ C D : ℕ, ∀ r : ℕ, ∃ n : ℕ, r ≤ n ∧ n ≤ r+C ∧
      2^n ≤ D * (oneStep S cut n).card := by
  obtain ⟨C,D,many⟩ := missed_density reg tr wf cut
  refine ⟨C,D,?_⟩
  intro r
  obtain ⟨n,lo,hi,count⟩ := many r
  exact ⟨n,lo,hi,count.trans (Nat.mul_le_mul_left D (card_le_card sdiff_subset))⟩

end SmallMachineRank.Entropy.Lookahead
