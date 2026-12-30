import OELRouteLift

/-!
# From single gap witnesses to simultaneous state lower bounds

One pair of paths can witness an entrance difference. A different pair
can witness a difference in first hitting time modulo three. Each can
be lifted to every position with a common high word for its two inputs.
No claim about unlabeled inputs or minimality of a reader is required.
-/

namespace OELRouteGaps
open OELRoutes

variable {n : Nat}

/-- State after exactly k zero bits, with no end-of-word signal. -/
def state (r : Reader n) (k : Nat) := r.takeBits r.start 0 k

theorem common (r : Reader n) {i j h : Nat} (hh : 0 < h)
    (eq : state r i = state r j) :
    r.label (2^i*h) = r.label (2^j*h) := by
  have split (k : Nat) : r.label (2^k*h) = r.output (r.read (state r k) h) := by
    have cut := r.append r.start (k := k) (p := 0) (Nat.pow_pos (by decide)) hh
    rw [Nat.zero_add] at cut
    exact congrArg r.output cut
  rw [split, split, eq]

/-- Every distance in this closed interval separates the two prefix states
at every position of either kind of reader. -/
def Covers (lo hi : Nat) : Prop :=
  ∀ d, lo ≤ d → d ≤ hi → ∀ {n : Nat} (r : Reader n), Separates r ∨ Clock r →
    ∀ k, state r k ≠ state r (k+d)

/-- The route and phase witnesses need only agree on d. -/
theorem single (d h g : Nat) {t e u f v a w b : Nat}
    (s : Via h t e) (l : Via (2^d*h) u f) (diff : (e = 1 ∧ f = 2) ∨ (e = 2 ∧ f = 1))
    (s' : Via g v a) (l' : Via (2^d*g) w b) (modDiff : v%3 ≠ w%3) :
    Covers d d := by
  intro j hj hj'
  have : j = d := by omega
  subst j
  intro n r law k eq
  rcases law with sep | clock
  · obtain ⟨H, pos, left, right⟩ := OELRouteLift.lift s l k
    rcases diff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sep _ _ _ _ left right (common r pos eq)
    · exact sep _ _ _ _ right left (common r pos eq).symm
  · obtain ⟨H, pos, left, right⟩ := OELRouteLift.lift s' l' k
    have phases := (left.phase clock).symm.trans (right.phase clock)
    rw [common r pos eq] at phases
    omega

theorem join {i j k : Nat} (a : Covers i j) (b : Covers (j+1) k) : Covers i k := by
  intro d lo hi
  by_cases h : d ≤ j
  · exact a d lo h
  exact b d (by omega) hi

/-- In fact any window of m+1 consecutive positions consists of distinct states. -/
theorem distinct {m : Nat} (cover : Covers 1 m) (r : Reader n)
    (law : Separates r ∨ Clock r) (start : Nat) :
    ((List.range (m+1)).map (fun i => state r (start+i))).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  apply List.pairwise_lt_range.imp_of_mem
  intro i j _ hj lt
  have top := List.mem_range.mp hj
  have h := cover (j-i) (by omega) (by omega) r law (start+i)
  rwa [show start+i+(j-i) = start+j by omega] at h

theorem lowerBound {m : Nat} (cover : Covers 1 m) (r : Reader n)
    (law : Separates r ∨ Clock r) : m+1 ≤ n := by
  have nd := distinct cover r law 0
  have h := countStates _ (List.finRange n) nd (fun _ _ => List.mem_finRange _)
  simpa only [List.length_map, List.length_range, List.length_finRange] using h

end OELRouteGaps
