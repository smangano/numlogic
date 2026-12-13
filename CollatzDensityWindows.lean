import Std

/-!
# Runs of equal labels in a finite interval

For indices of the class `511 + 1024*i`, label an index true if its seed
never reaches 1. The counting lemma works for arbitrary Boolean labels.
If there are many true entries and few changes between neighbors,
whole blocks of consecutive indices must have label true.
-/

namespace CollatzDensityWindows

/-- Number of true labels in the half-open interval [s,s+n). -/
def tally (p : Nat → Bool) (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally p s n + if p (s+n) then 1 else 0

/-- Edge from i to i+1. Counting edges with i<N includes the right
boundary of the last block. -/
def boundary (p : Nat → Bool) (i : Nat) : Bool := p i != p (i+1)

/-- The block of length L with first index b*L consists of true labels. -/
def fullBlock (p : Nat → Bool) (L b : Nat) : Bool :=
  decide (tally p (b*L) L = L)

theorem tally_add (p : Nat → Bool) (s m n : Nat) :
    tally p s (m+n) = tally p s m + tally p (s+m) n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    change tally p s (m+n) + (if p (s+(m+n)) then 1 else 0) =
      tally p s m + (tally p (s+m) n + if p ((s+m)+n) then 1 else 0)
    rw [ih, Nat.add_assoc, Nat.add_assoc s m n]

theorem tally_le (p : Nat → Bool) (s n : Nat) : tally p s n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => unfold tally; split <;> omega

theorem has_label (p : Nat → Bool) (s n : Nat) (h : 0 < tally p s n) :
    ∃ i < n, p (s+i) = true := by
  induction n with
  | zero => simp [tally] at h
  | succ n ih =>
    by_cases last : p (s+n) = true
    · exact ⟨n, Nat.lt_succ_self n, last⟩
    · obtain ⟨i, hi, label⟩ := ih (by simpa [tally, last] using h)
      exact ⟨i, by omega, label⟩

theorem tally_full_iff (p : Nat → Bool) (s n : Nat) :
    tally p s n = n ↔ ∀ i < n, p (s+i) = true := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have bound := tally_le p s n
    constructor
    · intro count
      have last : p (s+n) = true := by
        cases z : p (s+n) <;> simp_all [tally] <;> omega
      have prior : tally p s n = n := by simpa [tally, last] using count
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact ih.mp prior i lt
      · exact last
    · intro labels
      have prior := ih.mpr (fun i hi => labels i (by omega))
      simp [tally, prior, labels n (by omega)]

/-- Labels propagate across an interval when every intermediate edge
passes its test. The labels can include an endpoint and an elapsed clock. -/
theorem constant_on_clean {α : Type} (label : Nat → α) (failed : Nat → Bool)
    (compatible : ∀ i, failed i = false → label i = label (i+1))
    (s n : Nat) (clean : tally failed s n = 0) :
    ∀ i ≤ n, label (s+i) = label s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prior : tally failed s n = 0 := by unfold tally at clean; omega
    have last : failed (s+n) = false := by
      cases residue : failed (s+n)
      · rfl
      · simp [tally, residue] at clean
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with lt | rfl
    · exact ih prior i (by omega)
    · exact (compatible (s+n) last).symm.trans (ih prior n (Nat.le_refl n))

theorem constant_before (p : Nat → Bool) (s n : Nat)
    (noChange : tally (boundary p) s n = 0) :
    ∀ i ≤ n, p (s+i) = p s :=
  constant_on_clean p (boundary p) (by simp [boundary]) s n noChange

/-- Every hit in a block either certifies that block or requires a failed edge. -/
private theorem count_certificates (p failed cert : Nat → Bool) (L M : Nat)
    (certifies : ∀ b, tally failed (b*L) L = 0 → 0 < tally p (b*L) L → cert b = true) :
    tally p 0 (M*L) ≤ L*(tally failed 0 (M*L) + tally cert 0 M) := by
  induction M with
  | zero => simp [tally]
  | succ M ih =>
    let s := M*L
    have localBound : tally p s L ≤
        L*(tally failed s L + if cert M then 1 else 0) := by
      by_cases empty : tally p s L = 0
      · simp [empty]
      have enough : 1 ≤ tally failed s L + if cert M then 1 else 0 := by
        by_cases clean : tally failed s L = 0
        · have nonempty : 0 < tally p s L := by omega
          simp [clean, certifies M clean nonempty]
        · omega
      exact Nat.le_trans (tally_le p s L) (by simpa using Nat.mul_le_mul_left L enough)
    rw [Nat.succ_mul, tally_add, tally_add, tally]
    simp only [Nat.zero_add]
    calc
      _ ≤ _ := Nat.add_le_add ih localBound
      _ = _ := by rw [← Nat.mul_add]; congr 1; dsimp [s]; omega

/-- For M aligned blocks, every true entry belongs either to a wholly
true block or to a block containing a change. Each change is charged
by at most one block of L entries. -/
theorem block_bound (p : Nat → Bool) (L M : Nat) :
    tally p 0 (M*L) ≤ L*(tally (boundary p) 0 (M*L) + tally (fullBlock p L) 0 M) := by
  apply count_certificates
  intro b clean hit
  obtain ⟨i, hi, val⟩ := has_label p (b*L) L hit
  have uniform := constant_before p (b*L) L clean
  have first : p (b*L) = true := (uniform i (by omega)).symm.trans val
  have full := (tally_full_iff p (b*L) L).mpr (fun i hi => (uniform i (by omega)).trans first)
  simp [fullBlock, full]

/-- A certified block has a fast first seed and passes all edge tests,
including the edge to the next block. -/
def joinedBlock (fast failed : Nat → Bool) (L b : Nat) : Bool :=
  fast (b*L) && decide (tally failed (b*L) L = 0)

/-- A failed edge may still connect two fast seeds. Counting the actual
failures produces blocks with a certificate on every edge. -/
theorem joined_block_bound (fast failed : Nat → Bool)
    (compatible : ∀ i, failed i = false → fast i = fast (i+1)) (L M : Nat) :
    tally fast 0 (M*L) ≤ L*(tally failed 0 (M*L) + tally (joinedBlock fast failed L) 0 M) := by
  apply count_certificates
  intro b clean hit
  obtain ⟨i, hi, val⟩ := has_label fast (b*L) L hit
  have uniform := constant_on_clean fast failed compatible (b*L) L clean i (by omega)
  simp [joinedBlock, clean, uniform.symm.trans val]

/-- The first seed of each certified block is fast. Any label preserved
by a passing edge agrees for every seed of the block, for example the
pair giving its orbit endpoint and its elapsed ordinary time. -/
theorem joined_block_labels {α : Type} (fast failed : Nat → Bool) (label : Nat → α)
    (compatible : ∀ i, failed i = false → label i = label (i+1))
    (L b : Nat) (cert : joinedBlock fast failed L b = true) :
    fast (b*L) = true ∧ ∀ i ≤ L, label (b*L+i) = label (b*L) := by
  simp [joinedBlock] at cert
  exact ⟨cert.1, constant_on_clean label failed compatible (b*L) L cert.2⟩

/-- An excess of true entries over L times the number of changing edges
forces a solid length-L block, on the actual same arithmetic progression. -/
theorem exists_full_block (p : Nat → Bool) (L M : Nat)
    (excess : L*tally (boundary p) 0 (M*L) < tally p 0 (M*L)) :
    ∃ b < M, ∀ i < L, p (b*L+i) = true := by
  have pos : 0 < tally (fullBlock p L) 0 M := by
    by_cases hzero : tally (fullBlock p L) 0 M = 0
    · have bound := block_bound p L M
      rw [hzero, Nat.add_zero] at bound
      omega
    · omega
  obtain ⟨b, hb, hfull⟩ := has_label _ 0 M pos
  exact ⟨b, hb, (tally_full_iff _ _ _).mp (by simpa [fullBlock] using hfull)⟩

/-- At an arbitrary cutoff N, the unfinished block contributes at most
`N % L` true entries. A cover by one false index per complete block
therefore limits the true population to L times the boundary count
plus this remainder. -/
theorem covered_cutoff (p : Nat → Bool) (L N : Nat)
    (cover : ∀ b < N/L, ∃ i < L, p (b*L+i) = false) :
    tally p 0 N ≤ L*tally (boundary p) 0 N + N%L := by
  let M := N/L
  have exactEnd : M*L + N%L = N := by
    simpa [M, Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div N L
  have bound : tally p 0 (M*L) ≤ L*tally (boundary p) 0 (M*L) := by
    apply Nat.le_of_not_lt
    intro excess
    obtain ⟨b, hb, allTrue⟩ := exists_full_block p L M excess
    obtain ⟨i, hi, hfalse⟩ := cover b hb
    have both := allTrue i hi
    simp [hfalse] at both
  have count := tally_add p 0 (M*L) (N%L)
  have edges := tally_add (boundary p) 0 (M*L) (N%L)
  rw [exactEnd] at count edges
  have edgeBound : tally (boundary p) 0 (M*L) ≤ tally (boundary p) 0 N := by omega
  rw [count]
  exact Nat.add_le_add (Nat.le_trans bound (Nat.mul_le_mul_left L edgeBound)) (tally_le _ _ _)

private theorem pad_zeros (p : Nat → Bool) (even : ∀ n, p (2*n) = p n) (s n : Nat) :
    p (2^s*n) = p n := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.pow_succ', Nat.mul_assoc, even, ih]

private theorem suffix_boundary (p : Nat → Bool) (even : ∀ n, p (2*n) = p n)
    (s n : Nat) (hit : ∃ r ≤ s, ∃ b < 2^r, p (2^r*n+b) = false)
    (bad : p n = true) :
    0 < tally (boundary p) (2^s*n) (2^s) := by
  obtain ⟨r, hrs, b, hb, good⟩ := hit
  let k := s-r
  have size : 2^k * 2^r = 2^s := by
    rw [← Nat.pow_add, show k+r = s by dsimp [k]; omega]
  have small : 2^k*b < 2^s := by
    rw [← size]
    exact Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos _)
  have padded := (pad_zeros p even k (2^r*n+b)).trans good
  rw [Nat.mul_add, ← Nat.mul_assoc, size] at padded
  by_cases hz : tally (boundary p) (2^s*n) (2^s) = 0
  · have agree := constant_before p (2^s*n) (2^s) hz (2^k*b) (by omega)
    rw [padded, pad_zeros p even s n, bad] at agree
    contradiction
  · omega

/-- Appending at most s binary digits can select a false-labeled
descendant of each parent. Padding this suffix by zeros and using the
even-child identity exhibits a changing edge in each true parent's
disjoint descendant block. There is no factor of 2^s on the bound. -/
theorem binary_suffix_cover (p : Nat → Bool) (even : ∀ n, p (2*n) = p n)
    (s start N : Nat)
    (cover : ∀ i < N, ∃ r ≤ s, ∃ b < 2^r, p (2^r*(start+i)+b) = false) :
    tally p start N ≤ tally (boundary p) (2^s*start) (2^s*N) := by
  induction N with
  | zero => simp [tally]
  | succ N ih =>
    have earlier := ih (fun i hi => cover i (by omega))
    have last : (if p (start+N) then 1 else 0) ≤
        tally (boundary p) (2^s*(start+N)) (2^s) := by
      by_cases bad : p (start+N) = true
      · simpa [bad] using suffix_boundary p even s (start+N) (cover N (by omega)) bad
      · simp [bad]
    rw [tally, Nat.mul_succ, tally_add, ← Nat.mul_add]
    exact Nat.add_le_add earlier last

end CollatzDensityWindows
