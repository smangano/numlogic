import CollatzPairWindows

/-! A repeated block of aligned pair choices puts a lower bound on the seed. -/
namespace CollatzPairFactorSeparation
open CollatzBalancedPairs CollatzPairWindows

variable {w e : Nat → Nat} {n : Nat}

private theorem rising (h : Path w e n) (i j : Nat) (lt : i < j) (room : j ≤ n) :
    w i < w j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := h.rise j (by omega)
    have := h.link j (by omega)
    have up : w j < w (j+1) := by omega
    rcases Nat.lt_or_eq_of_le (show i ≤ j by omega) with earlier | rfl
    · exact Nat.lt_trans (ih earlier (by omega)) up
    · exact up

/-- If a k-letter word occurs twice, the later initial state is at least
one full period of its required octal residue above the earlier state. -/
theorem repeat_separation (h : Path w e n) (i j k : Nat) (ordered : i < j)
    (room : j+k ≤ n) (same : ∀ t < k, e (i+t) = e (j+t)) :
    w i + 8^k ≤ w j := by
  let d := fun t => e (i+t)
  have left : Window (fun t => w (i+t)) d k := by
    exact ⟨fun t ht => h.bit _ (by omega), fun t ht => by
      simpa only [Nat.add_assoc] using h.link (i+t) (by omega)⟩
  have right : Window (fun t => w (j+t)) d k := by
    refine ⟨left.bit, fun t ht => ?_⟩
    unfold d
    rw [same t ht]
    simpa only [Nat.add_assoc] using h.link (j+t) (by omega)
  obtain ⟨r, _, all⟩ := normal_form d k left.bit
  obtain ⟨a, ha⟩ := all _ left
  obtain ⟨b, hb⟩ := all _ right
  have ha0 := ha 0 (Nat.zero_le _)
  have hb0 := hb 0 (Nat.zero_le _)
  simp only [Nat.add_zero, modulus_zero] at ha0 hb0
  have ord := rising h i j ordered (by omega)
  have ab : a < b := by
    apply Classical.byContradiction
    intro opposite
    have := Nat.mul_le_mul_left (8^k) (show b ≤ a by omega)
    omega
  have step := Nat.mul_le_mul_left (8^k) (show a+1 ≤ b by omega)
  rw [Nat.mul_succ] at step
  omega

/-- The first repeated block bounds the seed even for a finite prefix. -/
theorem repeat_seed_bound (h : Path w e n) (i j k : Nat) (ordered : i < j)
    (room : j+k ≤ n) (same : ∀ t < k, e (i+t) = e (j+t)) :
    8^(j+k) < 9^j * (w 0+1) := by
  have sep := repeat_separation h i j k ordered room same
  have grow := (h.growth 0 j (by omega)).2
  simp only [Nat.zero_add] at grow
  rw [Nat.pow_add]
  exact Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left (show 8^k < w j + 1 by omega) (Nat.pow_pos (by decide))) grow

/-- The word of k consecutive pair labels beginning at i. -/
def block (e : Nat → Nat) (k i : Nat) : List Nat :=
  (List.range k).map (fun t => e (i+t))

/-- The blocks starting at 0,...,m are pairwise distinct whenever the
upper bound for the state at m fits below one octal residue period. -/
theorem distinct_blocks (h : Path w e n) (m k : Nat) (room : m+k ≤ n)
    (small : 9^m * (w 0+1) ≤ 8^(m+k)) :
    ((List.range (m+1)).map (block e k)).Nodup := by
  apply List.pairwise_map.mpr
  refine List.pairwise_lt_range.imp_of_mem ?_
  intro i j hi hj lt same
  have bound : j ≤ m := by have := List.mem_range.mp hj; omega
  have agree (t : Nat) (ht : t < k) : e (i+t) = e (j+t) := by
    have hget := congrArg (fun l : List Nat => l[t]?) same
    simpa [block, List.getElem?_map, List.getElem?_eq_getElem, ht] using hget
  have sep := repeat_separation h i j k lt (by omega) agree
  have mono : w j ≤ w m := by
    rcases Nat.lt_or_eq_of_le bound with earlier | rfl
    · exact Nat.le_of_lt (rising h j m earlier (by omega))
    · exact Nat.le_refl _
  have grow := (h.growth 0 m (by omega)).2
  simp only [Nat.zero_add] at grow
  rw [Nat.pow_add] at small
  have := Nat.mul_lt_mul_of_pos_left (show 8^k < w m+1 by omega)
    (show 0 < 8^m from Nat.pow_pos (by decide))
  omega

set_option exponentiation.threshold 512 in
private theorem slope17 (b k : Nat) (hk : 27*b ≤ k) :
    9^(17*k) * 8^b ≤ 8^(18*k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have phase := Nat.pow_le_pow_left (show 9^(17*27) * 8 ≤ 8^(18*27) by decide) b
  have rest := Nat.pow_le_pow_left (show 9^17 ≤ 8^18 by decide) d
  rw [Nat.mul_pow] at phase
  rw [Nat.mul_add, Nat.mul_add, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc 17 27 b,
    ← Nat.mul_assoc 18 27 b, Nat.pow_mul 9 (17*27), Nat.pow_mul 8 (18*27),
    Nat.mul_right_comm]
  simpa only [Nat.pow_mul] using Nat.mul_le_mul phase rest

/-- For k at least 27 times an octal length bound for the seed, the
first 17k+1 blocks of length k must all differ. Only 18k labels are used. -/
theorem seventeen_blocks (h : Path w e n) (b k : Nat) (seed : w 0+1 ≤ 8^b)
    (wide : 27*b ≤ k) (room : 18*k ≤ n) :
    ((List.range (17*k+1)).map (block e k)).Nodup := by
  apply distinct_blocks h (17*k) k (by omega)
  rw [show 17*k+k=18*k by omega]
  exact Nat.le_trans (Nat.mul_le_mul_left _ seed) (slope17 b k wide)

/-- A tiling from the origin using a short word and a long word. The
functions specifying each word are read only below the indicated length. -/
structure TwoTiles (e short long : Nat → Nat) (a L : Nat) where
  cut : Nat → Prop
  origin : cut 0
  pos : 0 < a
  size : a ≤ L
  step : ∀ x, cut x →
    (cut (x+a) ∧ ∀ t < a, e (x+t) = short t) ∨
    (cut (x+L) ∧ ∀ t < L, e (x+t) = long t)

namespace TwoTiles

variable {short long : Nat → Nat} {a L : Nat}

private theorem nearby_cut (h : TwoTiles e short long a L) (x : Nat) :
    ∃ y, x ≤ y ∧ y < x+L ∧ h.cut y := by
  have pos := h.pos
  have size := h.size
  induction x with
  | zero => exact ⟨0, by omega, by omega, h.origin⟩
  | succ x ih =>
    obtain ⟨y, lo, hi, cut⟩ := ih
    rcases Nat.eq_or_lt_of_le lo with rfl | later
    · rcases h.step x cut with left | right
      · exact ⟨x+a, by omega, by omega, left.1⟩
      · exact ⟨x+L, by omega, by omega, right.1⟩
    · exact ⟨y, by omega, by omega, cut⟩

/-- Until a long word begins, the letters at a cut repeat the short word. -/
private theorem periodic_at (h : TwoTiles e short long a L) (t x : Nat) (cut : h.cut x)
    (none : ∀ d ≤ t, ¬(∀ q < L, e (x+d+q) = long q)) :
    e (x+t) = short (t % a) := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    rcases h.step x cut with left | right
    · by_cases inside : t < a
      · rw [Nat.mod_eq_of_lt inside]
        exact left.2 t inside
      · obtain ⟨u, eq⟩ := Nat.exists_eq_add_of_le (show a ≤ t by omega)
        have smaller : u < t := by have := h.pos; omega
        have shift := ih u smaller (x+a) left.1 (by
          intro d hd
          simpa only [Nat.add_assoc] using none (a+d) (by omega))
        rw [eq, ← Nat.add_assoc, Nat.add_mod_left]
        exact shift
    · exact False.elim (none 0 (Nat.zero_le _) (by simpa using right.2))

/-- Within L letters of any cut, one finds either the long word or the
first L letters of the periodic repetition of the short word. -/
private theorem marker (h : TwoTiles e short long a L) (x : Nat) (cut : h.cut x) :
    ∃ y, x ≤ y ∧ y < x+L ∧
      ((∀ q < L, e (y+q) = long q) ∨ (∀ q < L, e (y+q) = short (q % a))) := by
  have pos := h.pos
  have size := h.size
  by_cases found : ∃ d < L, ∀ q < L, e (x+d+q) = long q
  · obtain ⟨d, hd, word⟩ := found
    exact ⟨x+d, by omega, by omega, Or.inl word⟩
  · refine ⟨x, Nat.le_refl _, by omega, Or.inr (fun q hq => h.periodic_at q x cut ?_)⟩
    exact fun d hd word => found ⟨d, by omega, word⟩

/-- A word tiled by two words, of arbitrary lengths a ≤ L, must repeat
a length-L block with its later occurrence beginning before 5L. -/
theorem early_repeat (h : TwoTiles e short long a L) :
    ∃ i j, i < j ∧ j < 5*L ∧ ∀ t < L, e (i+t) = e (j+t) := by
  obtain ⟨i, _, ihi, hi⟩ := h.marker 0 h.origin
  obtain ⟨c, clo, chi, hc⟩ := h.nearby_cut L
  obtain ⟨j, jlo, jhi, hj⟩ := h.marker c hc
  obtain ⟨d, dlo, dhi, hd⟩ := h.nearby_cut (3*L)
  obtain ⟨l, llo, lhi, hl⟩ := h.marker d hd
  have pair {u v : Nat} {f : Nat → Nat} (le : u < v) (lt : v < 5*L)
      (hu : ∀ t < L, e (u+t) = f t) (hv : ∀ t < L, e (v+t) = f t) :
      ∃ i j, i < j ∧ j < 5*L ∧ ∀ t < L, e (i+t) = e (j+t) :=
    ⟨u, v, le, lt, fun t ht => (hu t ht).trans (hv t ht).symm⟩
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> rcases hl with hl | hl
  all_goals first | exact pair (by omega) (by omega) hi hj
                  | exact pair (by omega) (by omega) hi hl
                  | exact pair (by omega) (by omega) hj hl

/-- Six long-word lengths of an aligned orbit with a two-tile labeling
already require a seed growing exponentially in the long-word length. -/
theorem seed_bound (h : TwoTiles e short long a L) (path : Path w e n)
    (room : 6*L ≤ n) : (8^6)^L < (9^5)^L * (w 0+1) := by
  obtain ⟨i, j, ordered, early, same⟩ := h.early_repeat
  have sep := repeat_separation path i j L ordered (by omega) same
  have later := rising path j (5*L) early (by omega)
  have grow := (path.growth 0 (5*L) (by omega)).2
  simp only [Nat.zero_add] at grow
  rw [← Nat.pow_mul, ← Nat.pow_mul, show 6*L=5*L+L by omega, Nat.pow_add]
  exact Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left (show 8^L < w (5*L)+1 by omega) (Nat.pow_pos (by decide))) grow

/-- In particular, a fixed seed allows only bounded tile lengths.
A tiling at any scale L already requires w(0) ≥ 4^L. -/
theorem four_pow_le_seed (h : TwoTiles e short long a L) (path : Path w e n)
    (room : 6*L ≤ n) : 4^L ≤ w 0 := by
  have base := Nat.pow_le_pow_left (show 9^5 * 4 ≤ 8^6 by decide) L
  rw [Nat.mul_pow] at base
  have lower := Nat.lt_of_le_of_lt base (h.seed_bound path room)
  have := Nat.lt_of_mul_lt_mul_left lower
  omega

end TwoTiles
end CollatzPairFactorSeparation
