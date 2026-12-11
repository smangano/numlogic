import CollatzTernaryHistory

/-!
# Ternary sparsity across long gaps

At a boundary the paths are related by y=3x−2. A gap of length four
for T can switch the relation to y=6x−1. There may be arbitrarily many
gaps of length three within this second relation. A final gap of length
one restores the original relation. On G these gaps read 3, 3*, 2.
Here we bound the language of all windows, including partial blocks
at both ends. The automaton has two states and transition counts
[[2,1],[1,1]]. Its growth is below the ternary alphabet size.
-/

namespace CollatzGapLanguage

open CollatzTernaryHistory

/-- Order-zero entropy bound on visits to a height range.
Only the finite prefix through index n is considered. -/
def Sparse (A B : Nat) (y : Nat → Nat) (n : Nat) : Prop :=
  ∀ (m : Nat) (ts : List Nat), ts.Nodup →
    (∀ i ∈ ts, i ≤ n ∧ y i < B^m) → ts.length ≤ 2 * A^m

variable {g : Bool} {y a : Nat → Nat} {n : Nat}

private def add (b : Nat) (ws : List (List Nat)) := ws.map (b :: ·)

private def binary (u v : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => add u (binary u v k) ++ add v (binary u v k)

private theorem binary_size (u v k : Nat) : (binary u v k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [binary, add, ih, Nat.pow_succ, Nat.mul_two]

private theorem binary_mem (u v : Nat) (two : ∀ i < n, a i = u ∨ a i = v)
    (i k : Nat) (lo : k ≤ i) (hi : i ≤ n) :
    history a i k ∈ binary u v k := by
  induction k generalizing i with
  | zero => simp [history, binary]
  | succ k ih =>
    have mem := ih (i-1) (by omega) (by omega)
    rw [history, binary]
    rcases two (i-1) (by omega) with e|e
    · rw [e]; exact List.mem_append_left _ (List.mem_map_of_mem mem)
    · rw [e]; exact List.mem_append_right _ (List.mem_map_of_mem mem)

/-- This also works for two arbitrary, possibly very large, gap sizes. -/
theorem binary_bound (tr : Trace g y a n) (diff : Distinct y n)
    (u v : Nat) (two : ∀ i < n, a i = u ∨ a i = v) :
    Sparse 2 3 y n := by
  intro k ts nd small
  have count := tr.visits diff k ts nd small (binary u v k)
    (fun i mem le => binary_mem u v two i k le (small i mem).1)
  rw [binary_size] at count
  have : k < 2^k := Nat.lt_two_pow_self
  omega

/-- The flag is true inside a long block. The initial and final
states may be arbitrary, so the statement is stable under cutting. -/
def Edge (g before after : Bool) (b : Nat) : Prop :=
  match before, after with
  | false, false => b = 1 ∨ b = 2
  | false, true => b = if g then 3 else 4
  | true, true => b = 3
  | true, false => b = if g then 2 else 1

def Admitted (g : Bool) (a : Nat → Nat) (n : Nat) : Prop :=
  ∃ q : Nat → Bool, ∀ i < n, Edge g (q i) (q (i+1)) (a i)

/-- Each list encodes the possible histories ending in one flag state.
Duplicates in the cover are harmless. -/
private def cover (g : Bool) : Nat → Bool → List (List Nat)
  | 0, _ => [[]]
  | k+1, false => add 1 (cover g k false) ++ add 2 (cover g k false) ++
      add (if g then 2 else 1) (cover g k true)
  | k+1, true => add (if g then 3 else 4) (cover g k false) ++ add 3 (cover g k true)

private theorem covered (q : Nat → Bool) (edges : ∀ i < n, Edge g (q i) (q (i+1)) (a i))
    (i k : Nat) (lo : k ≤ i) (hi : i ≤ n) :
    history a i k ∈ cover g k (q i) := by
  induction k generalizing i with
  | zero => simp [history, cover]
  | succ k ih =>
    cases i with
    | zero => omega
    | succ i =>
      have old := ih i (by omega) (by omega)
      have edge := edges i hi
      rw [history, Nat.add_sub_cancel]
      cases e : q i <;> cases e' : q (i+1) <;> rw [e, e', Edge] at edge <;> rw [e] at old
      · rw [cover]
        apply List.mem_append_left
        rcases edge with rfl'|rfl'
        · rw [rfl']; exact List.mem_append_left _ (List.mem_map_of_mem old)
        · rw [rfl']; exact List.mem_append_right _ (List.mem_map_of_mem old)
      · rw [cover, edge]; exact List.mem_append_left _ (List.mem_map_of_mem old)
      · rw [cover, edge]; exact List.mem_append_right _ (List.mem_map_of_mem old)
      · rw [cover, edge]; exact List.mem_append_right _ (List.mem_map_of_mem old)

/-- The square of the transition matrix is [[5,3],[3,2]].
Multiplying the vector (8,5) gives (55,34) ≤ 7·(8,5). -/
private theorem cover_size (g : Bool) (m : Nat) :
    (cover g (2*(m+1)) false).length ≤ 8 * 7^m ∧
    (cover g (2*(m+1)) true).length ≤ 5 * 7^m := by
  induction m with
  | zero => simp [cover, add]
  | succ m ih =>
    rw [Nat.mul_succ 2 (m+1), Nat.pow_succ]
    generalize 2*(m+1) = z at ih ⊢
    simp only [cover, add, List.length_append, List.length_map]
    omega

private theorem overhead (m : Nat) : 2*(m+2) ≤ 7^(m+1) := by
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

/-- Visits below a cutoff are bounded even without any history if the
states in the segment are all different. -/
private theorem trivial_bound (B : Nat) (diff : Distinct y n) (ts : List Nat)
    (nd : ts.Nodup) (small : ∀ i ∈ ts, i ≤ n ∧ y i < B) :
    ts.length ≤ B := by
  have ys : (ts.map y).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ nd
    intro i j hi hj ne eq
    exact ne (diff i (small i hi).1 j (small j hj).1 eq)
  have sub : ts.map y ⊆ List.range B := by
    intro z hz
    obtain ⟨i, mem, rfl⟩ := List.mem_map.mp hz
    exact List.mem_range.mpr (small i mem).2
  simpa using CollatzTernaryHistory.size_of_subset _ _ ys sub

theorem long_bound (tr : Trace g y a n) (diff : Distinct y n)
    (lang : Admitted g a n) : Sparse 7 9 y n := by
  obtain ⟨q, edges⟩ := lang
  intro m ts nd small
  match m with
  | 0 => exact Nat.le_trans (trivial_bound _ diff ts nd small) (by decide)
  | 1 => exact Nat.le_trans (trivial_bound _ diff ts nd small) (by decide)
  | r+2 =>
    let k := 2*(r+2)
    have small' : ∀ i ∈ ts, i ≤ n ∧ y i < 3^k := by
      dsimp [k]
      rw [Nat.pow_mul]
      exact small
    have count := tr.visits diff k ts nd small'
      (cover g k false ++ cover g k true) (by
        intro i mem le
        have inList := covered q edges i k le (small i mem).1
        cases e : q i <;> rw [e] at inList
        · exact List.mem_append_left _ inList
        · exact List.mem_append_right _ inList)
    rw [List.length_append] at count
    have est := cover_size g (r+1)
    have := overhead r
    change (cover g (2*(r+2)) false).length ≤ 8 * 7^(r+1) ∧
      (cover g (2*(r+2)) true).length ≤ 5 * 7^(r+1) at est
    dsimp [k] at count
    rw [Nat.pow_succ 7 (r+1)]
    omega

end CollatzGapLanguage
