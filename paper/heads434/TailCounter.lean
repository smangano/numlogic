import DepthBudget

/-!
# The relational core of a quadratic example for a shared prefix

All lists are written low bit first. The last run is therefore the high
run. This file checks the arithmetic, the transitive well-founded order,
and its accepted aligned pairs. The size of a two-tape reader implementing
the comparison is a separate question.
-/

namespace SmallMachineRank.TailCounter
open SmallMachineU.EnvelopeLower

def height (n : ℕ) := n*(n+1)

/-- A unary suffix consisting of a one followed by cycles of lengths
n+1 and n+2. -/
def allowed (n b : ℕ) : Prop :=
  ∃ c d : ℕ, b = 1 + c*(n+1) + d*(n+2)

theorem excluded (n : ℕ) : ¬ allowed n (height n) := by
  rintro ⟨c,d,eq⟩
  have mul : d+1 + (c+d)*(n+1) = n*(n+1) := by
    unfold height at eq
    rw [eq]
    ring
  have dvd : n+1 ∣ d+1 := by
    apply (Nat.dvd_add_iff_left (dvd_mul_left (n+1) (c+d))).mpr
    rw [mul]
    exact dvd_mul_left _ _
  have le := Nat.le_of_dvd (Nat.succ_pos d) dvd
  have := Nat.mul_le_mul_right (n+1) (show n ≤ c+d by omega)
  omega

theorem allowed_offset (n e : ℕ) (he : 0 < e) (div : n+1 ∣ e) :
    allowed n (height n + e) := by
  obtain ⟨m,rfl⟩ := div
  cases m with
  | zero => simp at he
  | succ m => exact ⟨m,n,by unfold height; ring⟩

def blocks (n : ℕ) : ℕ → List Bool
  | 0 => []
  | r+1 => blocks n r ++ List.replicate n true ++ [false]

private def tick (i : ℕ) (b : Bool) : ℕ := if b then i+1 else 0

/-- Number of consecutive ones after the last zero, or the whole
length when there is no zero. -/
def terminal (w : List Bool) : ℕ := w.foldl tick 0

private lemma ones (i b : ℕ) : (List.replicate b true).foldl tick i = i+b := by
  induction b generalizing i with
  | zero => simp
  | succ b ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    simp [tick, Nat.add_comm, Nat.add_left_comm]

theorem terminal_blocks (n r b : ℕ) :
    terminal (blocks n r ++ List.replicate b true) = b := by
  cases r <;> simp [terminal,blocks,List.foldl_append,ones,tick]

theorem count_blocks (n r b : ℕ) :
    (blocks n r ++ List.replicate b true).count false = r := by
  have zero (m : ℕ) : (List.replicate m true).count false = 0 := by
    induction m with
    | zero => simp
    | succ m ih => simp [List.replicate_succ,ih]
  have h : (blocks n r).count false = r := by
    induction r with
    | zero => simp [blocks]
    | succ r ih => simp [blocks,ih,zero]
  simp [h,zero]

/-- The first clause sends every word with n zeros to every word
outside that class. The second clause compares the final run of x
against a sequence of full blocks on the other tape. -/
def wordCmp (n : ℕ) (x y : List Bool) : Prop :=
  x.count false = n ∧ (y.count false ≠ n ∨
    ∃ r b : ℕ, y = blocks n r ++ List.replicate b true ∧
      terminal x = r*(n+1) ∧ allowed n b)

def cmp (n : ℕ) : Rel := fun x y => wordCmp n (bits x) (bits y)

private theorem inside {n : ℕ} {x y : List Bool} (h : wordCmp n x y)
    (hy : y.count false = n) : terminal x = height n ∧ terminal y ≠ height n := by
  obtain ⟨r,b,rfl,hx,ok⟩ := h.2.resolve_left (not_not.mpr hy)
  rw [count_blocks] at hy
  subst r
  rw [terminal_blocks]
  exact ⟨hx, fun e => excluded n (e ▸ ok)⟩

theorem transitive (n : ℕ) : Trans (cmp n) := by
  intro x y z _ _ _ hxy hyz
  refine ⟨hxy.1,Or.inl ?_⟩
  intro hz
  exact (inside hxy hyz.1).2 (inside hyz hz).1

def score (n : ℕ) (x : List Bool) : ℕ :=
  if x.count false = n then (if terminal x = height n then 2 else 1) else 0

theorem decreases {n : ℕ} {x y : List Bool} (h : wordCmp n x y) :
    score n y < score n x := by
  unfold score
  rw [ite_eq_left h.1]
  by_cases hy : y.count false = n
  · obtain ⟨src,dst⟩ := inside h hy
    rw [ite_eq_left hy,ite_eq_left src,ite_eq_right dst]
    decide
  · rw [ite_eq_right hy]
    split <;> decide

theorem wellFounded (n : ℕ) : WellFounded (Edge (cmp n)) := by
  apply Subrelation.wf _ (InvImage.wf (fun x => score n (bits x)) Nat.lt_wfRel.wf)
  exact fun {_ _} h => decreases h.2.2

private lemma represent (p : List Bool) {a : ℕ} (ha : 0 < a) :
    ∃ x : ℕ, 0 < x ∧ bits x = p ++ List.replicate a true := by
  apply of_bits
  rw [List.getLast?_append,List.getLast?_replicate,ite_eq_right ha.ne']
  rfl

theorem aligned_pair {n e : ℕ} (hn : 0 < n) (he : 0 < e) (div : n+1 ∣ e) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
      bits x = blocks n n ++ List.replicate (height n) true ∧
      bits y = blocks n n ++ List.replicate (height n+e) true ∧ cmp n x y := by
  have ha : 0 < height n := Nat.mul_pos hn (Nat.succ_pos n)
  obtain ⟨x,hx,bx⟩ := represent (blocks n n) ha
  obtain ⟨y,hy,by'⟩ := represent (blocks n n) (show 0 < height n+e by omega)
  refine ⟨x,y,hx,hy,bx,by',?_⟩
  unfold cmp
  rw [bx,by']
  exact ⟨count_blocks _ _ _,Or.inr ⟨n,_,rfl,terminal_blocks _ _ _,allowed_offset n e he div⟩⟩

theorem lcm_pair {n : ℕ} (hn : 0 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
      bits x = blocks n n ++ List.replicate (height n) true ∧
      bits y = blocks n n ++ List.replicate (height n+Nat.lcmUpto (4*n+6)) true ∧
      cmp n x y :=
  aligned_pair hn (Nat.lcmUpto_pos _) (Depth.divides_lcm (Nat.succ_pos n) (by omega))

end SmallMachineRank.TailCounter
