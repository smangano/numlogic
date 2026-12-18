import Std

/-!
# Block spread from aggregate shift disagreement

A Boolean label is assigned to each offset in a consecutive integer
interval. In the inverse-tree application the label says whether the
seed reaches 1 by a fixed ordinary-step deadline. A block fixes the high
bits when its length is a power of two and the base is aligned.

The shift hypothesis below is a count over the whole interval for each
shift. There is no independence assumption within or between blocks.
The result is finite. It does not assume any Collatz estimates.
-/

namespace CollatzBlockMix

/-- Sum over the offsets 0 through n - 1. -/
def total (n : Nat) (f : Nat → Nat) : Nat :=
  ((List.range n).map f).sum

private theorem zero (f : Nat → Nat) : total 0 f = 0 := rfl

private theorem last (n : Nat) (f : Nat → Nat) :
    total (n+1) f = total n f + f n := by
  simp [total,List.range_succ]

private theorem first (n : Nat) (f : Nat → Nat) :
    total (n+1) f = f 0 + total n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [last,zero]
  | succ n ih => rw [last,ih,last n (fun i => f (i+1)),Nat.add_assoc]

private theorem adjacent (n k : Nat) (f : Nat → Nat) :
    total (n+k) f = total n f + total k (fun i => f (n+i)) := by
  induction k with
  | zero => simp [zero]
  | succ k ih => rw [← Nat.add_assoc,last,ih,last k (fun i => f (n+i)),Nat.add_assoc]

private theorem regroup (b H : Nat) (f : Nat → Nat) :
    total b (fun j => total H (fun i => f (j*H+i))) = total (b*H) f := by
  induction b with
  | zero => simp [zero]
  | succ b ih => rw [last,ih,Nat.succ_mul,adjacent]

private theorem add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp [zero]
  | succ n ih => rw [last,ih,last,last]; omega

private theorem scale (n k : Nat) (f : Nat → Nat) :
    total n (fun i => k*f i) = k*total n f := by
  induction n with
  | zero => simp [zero]
  | succ n ih => rw [last,ih,last,Nat.mul_add]

private theorem swap (m n : Nat) (f : Nat → Nat → Nat) :
    total m (fun i => total n (f i)) = total n (fun j => total m (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [zero]
    induction m with
    | zero => rfl
    | succ m ih => rw [last,ih]
  | succ n ih =>
    simp only [last n]
    rw [add,ih]

private theorem mono {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    rw [last,last]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

private theorem cap {n E : Nat} {f : Nat → Nat} (h : ∀ i < n, f i ≤ E) :
    total n f ≤ n*E := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    rw [last,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

/-- Labels set to true on [start, start+n). -/
def hits (F : Nat → Bool) (start n : Nat) : Nat :=
  total n (fun i => (F (start+i)).toNat)

/-- Labels set to false on [start, start+n). -/
def misses (F : Nat → Bool) (start n : Nat) : Nat :=
  total n (fun i => (!F (start+i)).toNat)

theorem split (F : Nat → Bool) (start H : Nat) :
    hits F start H + misses F start H = H := by
  unfold hits misses
  induction H with
  | zero => simp [zero]
  | succ H ih =>
    rw [last,last]
    have balance : (F (start+H)).toNat + (!F (start+H)).toNat = 1 :=
      by cases F (start+H) <;> rfl
    omega

/-- Count blocks with fewer than a hits, among b successive blocks
of length H, starting at offset zero. -/
def poor (F : Nat → Bool) (b H a : Nat) : Nat :=
  total b (fun j => if hits F (j*H) H < a then 1 else 0)

/-- Pairs with one hit and one miss, both within a single block.
Each unordered pair counts once. -/
def mixed (F : Nat → Bool) (b H : Nat) : Nat :=
  total b (fun j => hits F (j*H) H * misses F (j*H) H)

/-- For shift d count all starting offsets x < N at which the labels
disagree. This permits x+d outside the interval at the upper end. -/
def disagreements (F : Nat → Bool) (N d : Nat) : Nat :=
  total N (fun x => (F x != F (x+d)).toNat)

private theorem miss_sum (F : Nat → Bool) (b H : Nat) :
    total b (fun j => misses F (j*H) H) = misses F 0 (b*H) := by
  simp only [misses,Nat.zero_add]
  exact regroup b H (fun x => (!F x).toNat)

private theorem mixed_first (F : Nat → Bool) (start n : Nat) :
    hits F start (n+1) * misses F start (n+1) =
      total (n+1) (fun d => (F start != F (start+d)).toNat) +
      hits F (start+1) n * misses F (start+1) n := by
  unfold hits misses
  rw [first,first n (fun i => (!F (start+i)).toNat),first n
    (fun d => (F start != F (start+d)).toNat)]
  simp only [Nat.add_zero,Nat.add_assoc, Nat.add_comm 1]
  cases h : F start <;> simp [Nat.add_mul,Nat.mul_add]

private theorem mixed_block (F : Nat → Bool) (start H : Nat) :
    hits F start H * misses F start H ≤
      total H (fun i => total H (fun d => (F (start+i) != F (start+i+d)).toNat)) := by
  induction H generalizing start with
  | zero => simp [hits,misses,zero]
  | succ n ih =>
    rw [mixed_first,first (f := fun i => total (n+1) (fun d =>
      (F (start+i) != F (start+i+d)).toNat))]
    simp only [Nat.add_zero]
    apply Nat.add_le_add_left
    refine Nat.le_trans (ih (start+1)) (mono ?_)
    intro i _
    rw [show start+(i+1) = start+1+i by omega,last]
    omega

/-- The only mixing input is a bound on disagreements at fixed shifts.
Using all shifts discards the block restriction only after pairing. -/
theorem mixed_le_shifts (F : Nat → Bool) (b H : Nat) :
    mixed F b H ≤ total H (disagreements F (b*H)) := by
  let f (x d : Nat) := (F x != F (x+d)).toNat
  have join := regroup b H (fun x => total H (f x))
  unfold mixed
  refine Nat.le_trans (mono (g := fun j => total H
    (fun i => total H (f (j*H+i)))) (fun j _ => mixed_block F (j*H) H)) ?_
  rw [join,swap]
  exact Nat.le_refl _

/-- Pay for all misses in poor blocks, and charge every other miss to
at least a mixed pairs. No positivity assumption is needed to state
the inequality without division. -/
theorem spread (F : Nat → Bool) (b H a : Nat) :
    a * misses F 0 (b*H) ≤ a*H * poor F b H a + mixed F b H := by
  rw [← miss_sum,poor,mixed,← scale,← scale,← add]
  apply mono
  intro j _
  have h := split F (j*H) H
  by_cases low : hits F (j*H) H < a
  · rw [if_pos low,Nat.mul_one]
    exact Nat.le_trans (Nat.mul_le_mul_left a (by omega)) (Nat.le_add_right _ _)
  rw [if_neg low,Nat.mul_zero,Nat.zero_add]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Conversely each poor block contributes at least H+1-a misses. -/
theorem poor_cost (F : Nat → Bool) (b H a : Nat) :
    (H+1-a) * poor F b H a ≤ misses F 0 (b*H) := by
  rw [← miss_sum,poor,← scale]
  apply mono
  intro j _
  have h := split F (j*H) H
  split <;> simp <;> omega

/-- A uniform cap E for all shifts contributes at most H*E. -/
theorem shift_budget (F : Nat → Bool) (b H E : Nat)
    (bound : ∀ d < H, disagreements F (b*H) d ≤ E) :
    mixed F b H ≤ H*E :=
  Nat.le_trans (mixed_le_shifts F b H) (cap bound)

/-- If every shift d < H disagrees in at most E out of bH positions,
the number of misses is at most H times the poor block count plus
H*E/a. The direct converse is poor_cost. -/
theorem spread_by_shifts (F : Nat → Bool) (b H a E : Nat)
    (bound : ∀ d < H, disagreements F (b*H) d ≤ E) :
    a * misses F 0 (b*H) ≤ a*H * poor F b H a + H*E :=
  Nat.le_trans (spread F b H a) (Nat.add_le_add_left (shift_budget F b H E bound) _)

/-- Number of labels changed by replacing each block by its majority. -/
def minority (F : Nat → Bool) (b H : Nat) : Nat :=
  total b (fun j => min (hits F (j*H) H) (misses F (j*H) H))

private theorem min_product (x y : Nat) :
    (x+y)*min x y ≤ 2*(x*y) := by
  rcases Nat.le_total x y with h|h
  · rw [Nat.min_eq_left h,Nat.add_mul,Nat.mul_comm y x]
    have := Nat.mul_le_mul_left x h
    omega
  · rw [Nat.min_eq_right h,Nat.add_mul]
    have := Nat.mul_le_mul_right y h
    omega

/-- A consequence independent of the global fraction of hits. Most
seeds have their block's majority label whenever E is sublinear. -/
theorem minority_by_shifts (F : Nat → Bool) (b H E : Nat) (pos : 0 < H)
    (bound : ∀ d < H, disagreements F (b*H) d ≤ E) :
    minority F b H ≤ 2*E := by
  have cost : H * minority F b H ≤ 2 * mixed F b H := by
    rw [minority,mixed,← scale,← scale]
    apply mono
    intro j _
    have h := min_product (hits F (j*H) H) (misses F (j*H) H)
    rw [split] at h
    exact h
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm]
  exact Nat.le_trans cost (Nat.mul_le_mul_left _ (shift_budget F b H E bound))

end CollatzBlockMix
