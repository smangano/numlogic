import SmallMachineRankSublinear

/-!
# Controlled prefix growth by concatenating ballot words

A block of m steps has enough odd choices to pay for K steps. Because
the chosen weight is the least possible, its surplus costs at most
K - m + 2 bits. A prefix of a concatenation has only one unfinished
block, so the uncertainty in the surplus is bounded independently of
the number of complete blocks.
-/
namespace SmallMachineRank.Entropy

private theorem block_ceiling (K : ℕ) : 3^threshold K ≤ 2^(K+2) := by
  cases h : threshold K with
  | zero => exact Nat.one_le_pow _ _ (by decide)
  | succ k =>
    have low : 3^k < 2^K :=
      Nat.lt_of_not_ge fun ge => by have := threshold_min ge; omega
    rw [Nat.pow_succ,Nat.pow_add]
    exact Nat.mul_le_mul low.le (by decide)

private theorem partial_ceiling {u : List Bool} {i m t : ℕ} (hi : i ≤ m) :
    3^((u.take i).count true) ≤ 2^(i+t+2*m) := by
  have short : (u.take i).count true ≤ i :=
    List.count_le_length.trans (by rw [List.length_take]; omega)
  calc
    _ ≤ 3^i := Nat.pow_le_pow_right (by decide) short
    _ ≤ (2^2)^i := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Each of the l blocks can be chosen independently. The final d
positions are odd, so every prefix has nonnegative multiplicative
surplus. The upper bound holds even inside the blocks. -/
theorem ballot_blocks {m K : ℕ} (hm : 0 < m) (long : m ≤ K) (room : threshold K ≤ m) :
    ∃ A : ℕ, m.choose (threshold K) ≤ m * A ∧
    ∀ l d : ℕ, d < m → ∃ W : Finset (List Bool), A^l ≤ W.card ∧
      ∀ w ∈ W, w.length = l*m+d ∧ w.count true = l*(threshold K)+d ∧
        (∀ i ≤ l*m+d, 2^i ≤ 3^((w.take i).count true)) ∧
        (∀ i ≤ l*m+d, 3^((w.take i).count true) ≤ 2^(i+l*(K-m+2)+2*m)) := by
  have grow := (Nat.pow_le_pow_right (by decide : 0 < 2) long).trans (threshold_pow K)
  obtain ⟨S,many,good⟩ := ballot m (threshold K) hm room grow
  refine ⟨S.card,many,?_⟩
  intro l d hd
  induction l with
  | zero =>
    refine ⟨{List.replicate d true},by simp,?_⟩
    intro w hw
    obtain rfl := Finset.mem_singleton.mp hw
    simp only [Nat.zero_mul,Nat.zero_add,List.length_replicate,
      List.count_replicate,beq_self_eq_true,if_true,true_and]
    constructor
    · intro i hi
      rw [List.take_replicate,Nat.min_eq_left hi,List.count_replicate,if_pos (by decide)]
      exact Nat.pow_le_pow_left (by decide) _
    · intro i hi
      exact partial_ceiling (by omega)
  | succ l ih =>
    obtain ⟨W,size,safe⟩ := ih
    let join := fun p : List Bool × List Bool => p.1 ++ p.2
    have inj : Set.InjOn join ↑(S ×ˢ W) := by
      intro p hp q hq eq
      have left := (good p.1 (Finset.mem_product.mp hp).1).1
      have right := (good q.1 (Finset.mem_product.mp hq).1).1
      obtain ⟨a,b⟩ := List.append_inj eq (left.trans right.symm)
      exact Prod.ext a b
    refine ⟨(S ×ˢ W).image join,?_,?_⟩
    · rw [Finset.card_image_iff.mpr inj,Finset.card_product,Nat.pow_succ']
      exact Nat.mul_le_mul_left _ size
    intro w hw
    obtain ⟨⟨u,v⟩,mem,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp mem
    obtain ⟨len,cnt,rise⟩ := good u hu
    obtain ⟨rest,weight,up,cap⟩ := safe v hv
    dsimp only [join]
    rw [Nat.succ_mul l m,Nat.succ_mul l (threshold K),Nat.succ_mul l (K-m+2)]
    simp only [List.length_append,List.count_append,len,cnt,rest,weight]
    refine ⟨by omega,by omega,?_,?_⟩
    · intro i hi
      by_cases early : i ≤ m
      · rw [List.take_append_of_le_length (show i ≤ u.length by omega)]
        exact rise _ early
      rw [List.take_append,List.take_of_length_le (show u.length ≤ i by omega),
        List.count_append,cnt,len,Nat.pow_add]
      have h := Nat.mul_le_mul grow (up (i-m) (by omega))
      rwa [← Nat.pow_add,Nat.add_sub_of_le (by omega : m ≤ i)] at h
    · intro i hi
      by_cases early : i ≤ m
      · exact partial_ceiling early
      rw [List.take_append,List.take_of_length_le (show u.length ≤ i by omega),
        List.count_append,cnt,len,Nat.pow_add]
      have h := Nat.mul_le_mul (block_ceiling K) (cap (i-m) (by omega))
      rw [← Nat.pow_add 2] at h
      exact h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

end SmallMachineRank.Entropy
