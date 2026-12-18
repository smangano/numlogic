import CollatzTernaryHistory

/-!
# A small integer relation from a rectangular array

Use base H+1 for the coefficient vectors and a large enough base for the
row evaluations. A collision of the latter gives signed coefficients from
the difference of two distinct vectors. All counts include the case of
zero rows.
-/

namespace CollatzHankelBox

def dot : List Int → (Nat → Nat) → Int
  | [], _ => 0
  | c :: cs, f => c * (f 0 : Int) + dot cs (fun j => f (j+1))

def mass : List Int → Nat
  | [] => 0
  | c :: cs => c.natAbs + mass cs

private theorem collision {n m : Nat} (f : Nat → Nat)
    (small : ∀ i < n, f i < m) (more : m < n) :
    ∃ x < n, ∃ y < n, x ≠ y ∧ f x = f y := by
  apply Classical.byContradiction
  intro no
  have unique : ((List.range n).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro x y hx hy ne eq
    exact no ⟨x, List.mem_range.mp hx, y, List.mem_range.mp hy, ne, eq⟩
  have inside : (List.range n).map f ⊆ List.range m := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    exact List.mem_range.mpr (small _ (List.mem_range.mp hi))
  have h := CollatzTernaryHistory.size_of_subset _ _ unique inside
  simp only [List.length_map, List.length_range] at h
  exact Nat.not_le_of_lt more h

/-- Encode the evaluations as a single natural number. -/
private def pack (b : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | r+1, f => f r + b * pack b r f

private theorem pack_lt (b r : Nat) (f : Nat → Nat)
    (h : ∀ i < r, f i < b) : pack b r f < b^r := by
  induction r with
  | zero => simp [pack]
  | succ r ih =>
    have e := Nat.mul_le_mul_left b (show pack b r f + 1 ≤ b^r from
      ih (fun i hi => h i (by omega)))
    rw [Nat.mul_succ] at e
    rw [pack, Nat.pow_succ']
    have := h r (by omega)
    omega

private theorem unpack {b : Nat} (r : Nat) (f g : Nat → Nat)
    (hf : ∀ i < r, f i < b) (hg : ∀ i < r, g i < b)
    (eq : pack b r f = pack b r g) : ∀ i < r, f i = g i := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [pack, pack] at eq
    have ef := hf r (by omega)
    have eg := hg r (by omega)
    have last := congrArg (· % b) eq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ef, Nat.mod_eq_of_lt eg] at last
    have rest : pack b r f = pack b r g := by
      apply Nat.mul_left_cancel (by omega : 0 < b)
      omega
    intro i hi
    by_cases e : i = r
    · rw [e, last]
    · exact ih (fun j hj => hf j (by omega)) (fun j hj => hg j (by omega))
        rest i (by omega)

/-- Evaluate the low n digits of x in base H+1 on a row. -/
private def eval (H : Nat) : Nat → Nat → (Nat → Nat) → Nat
  | 0, _, _ => 0
  | n+1, x, f => x % (H+1) * f 0 + eval H n (x/(H+1)) (fun j => f (j+1))

private theorem eval_le (H n B x : Nat) (f : Nat → Nat)
    (h : ∀ j < n, f j ≤ B) : eval H n x f ≤ n * B * H := by
  induction n generalizing x f with
  | zero => simp [eval]
  | succ n ih =>
    have lo : x % (H+1) ≤ H := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    have hi := Nat.mul_le_mul lo (h 0 (by omega))
    have rest := ih (x/(H+1)) (fun j => f (j+1)) (fun j hj => h _ (by omega))
    rw [eval, Nat.succ_mul, Nat.add_mul, Nat.mul_comm B H]
    omega

private def diff (H : Nat) : Nat → Nat → Nat → List Int
  | 0, _, _ => []
  | n+1, x, y => (((x%(H+1) : Nat) : Int) - ((y%(H+1) : Nat) : Int)) ::
      diff H n (x/(H+1)) (y/(H+1))

private theorem diff_spec (H n x y : Nat) (hx : x < (H+1)^n) (hy : y < (H+1)^n) :
    (diff H n x y).length = n ∧ mass (diff H n x y) ≤ n*H ∧
    (mass (diff H n x y) = 0 → x = y) ∧
    ∀ f, dot (diff H n x y) f = (eval H n x f : Int) - (eval H n y f : Int) := by
  induction n generalizing x y with
  | zero =>
    simp only [Nat.pow_zero] at hx hy
    simp [diff, mass, dot, eval, show x = y by omega]
  | succ n ih =>
    rw [Nat.pow_succ'] at hx hy
    obtain ⟨len, bound, same, sum⟩ := ih _ _ (Nat.div_lt_of_lt_mul hx)
      (Nat.div_lt_of_lt_mul hy)
    have lx := Nat.mod_lt x (by omega : 0 < H+1)
    have ly := Nat.mod_lt y (by omega : 0 < H+1)
    rw [diff, List.length_cons, len, mass, Nat.succ_mul]
    refine ⟨rfl, by omega, ?_, ?_⟩
    · intro zero
      have eq := same (by omega)
      have ex := Nat.mod_add_div x (H+1)
      have ey := Nat.mod_add_div y (H+1)
      rw [eq] at ex
      omega
    · intro f
      rw [dot, sum, eval, eval, Int.sub_mul]
      simp only [Int.natCast_mul, Int.natCast_add]
      omega

/-- Arbitrary width and coefficient budget. The number of possible
coefficient vectors must exceed the number of packed row evaluations. -/
theorem box_of_count (r n B H : Nat) (rows : Nat → Nat → Nat)
    (bound : ∀ i < r, ∀ j < n, rows i j ≤ B)
    (more : (n*B*H+1)^r < (H+1)^n) :
    ∃ p : List Int, p.length = n ∧ 0 < mass p ∧
      mass p ≤ n*H ∧ ∀ i < r, dot p (rows i) = 0 := by
  let values := fun x i => eval H n x (rows i)
  have small (x i : Nat) (hi : i < r) : values x i < n*B*H+1 :=
    Nat.lt_succ_of_le (eval_le H n B x _ (bound i hi))
  obtain ⟨x, hx, y, hy, ne, eq⟩ := collision (fun x => pack (n*B*H+1) r (values x))
    (fun x _ => pack_lt _ _ _ (small x)) more
  have same := unpack r _ _ (small x) (small y) eq
  obtain ⟨len, upper, zero, dot_eq⟩ := diff_spec H n x y hx hy
  refine ⟨_, len, Nat.pos_of_ne_zero (fun e => ne (zero e)), upper, ?_⟩
  intro i hi
  rw [dot_eq, show eval H n x (rows i) = eval H n y (rows i) from same i hi,
    Int.sub_self]

/-- With r rows and 2r+1 columns, row entries bounded by B admit a
nonzero signed annihilator of mass at most (2r+1)((2r+1)B+1). -/
theorem box (r B : Nat) (rows : Nat → Nat → Nat)
    (bound : ∀ i < r, ∀ j < 2*r+1, rows i j ≤ B) :
    ∃ p : List Int, p.length = 2*r+1 ∧ 0 < mass p ∧
      mass p ≤ (2*r+1)*((2*r+1)*B+1) ∧ ∀ i < r, dot p (rows i) = 0 := by
  let n := 2*r+1
  let H := n*B+1
  apply box_of_count r n B H rows bound
  have e : H*H = n*B*H+H := Nat.succ_mul _ _
  have small : n*B*H+1 ≤ H^2 := by rw [Nat.pow_two]; omega
  apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left small r)
  rw [← Nat.pow_mul]
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0 < H)
    (show 2*r ≤ n by omega)) (Nat.pow_lt_pow_left (by omega) (by omega))

/-- A homogeneous rational recurrence on the first n terms, written
with one nonzero common denominator. The r earlier coefficients run
from oldest to newest. -/
def Recurs (b : Nat → Nat) (r n : Nat) : Prop :=
  ∃ (q : Int) (c : List Int), q ≠ 0 ∧ c.length = r ∧
    ∀ i, i+r < n → q * (b (i+r) : Int) = dot c (fun j => b (i+j))

/-- Signed dot product for intermediate row and column evaluations. -/
def lin : List Int → (Nat → Int) → Int
  | [], _ => 0
  | c :: cs, f => c * f 0 + lin cs (fun j => f (j+1))

private theorem lin_zero (p : List Int) (g : Nat → Int)
    (h : ∀ j < p.length, g j = 0) : lin p g = 0 := by
  induction p generalizing g with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons] at h
    rw [lin, h 0 (by omega), ih _ (fun j hj => h _ (by omega))]
    simp

theorem lin_scale (p : List Int) (a : Int) (f : Nat → Nat) (g : Nat → Int)
    (h : ∀ j < p.length, g j = a * (f j : Int)) :
    lin p g = a * dot p f := by
  induction p generalizing f g with
  | nil => simp [lin, dot]
  | cons c cs ih =>
    rw [List.length_cons] at h
    rw [lin, h 0 (by omega), dot, Int.mul_add, Int.mul_left_comm c,
      ih (fun j => f (j+1)) _ (fun j hj => h _ (by omega))]

private theorem lin_add (p : List Int) (a : Int) (f : Nat → Nat) (g : Nat → Int) :
    lin p (fun j => a * (f j : Int) + g j) = a * dot p f + lin p g := by
  induction p generalizing f g with
  | nil => simp [lin, dot]
  | cons c cs ih =>
    rw [lin, dot, lin, Int.mul_add c, Int.mul_left_comm c, Int.mul_add a,
      ih (fun j => f (j+1)) (fun j => g (j+1))]
    omega

theorem commute (p c : List Int) (g : Nat → Nat → Nat) :
    lin p (fun j => dot c (g j)) = lin c (fun k => dot p (fun j => g j k)) := by
  induction p generalizing g with
  | nil => exact (lin_zero c _ (fun _ _ => rfl)).symm
  | cons a ps ih =>
    rw [lin, ih (fun j => g (j+1))]
    simp only [dot]
    rw [lin_add]

/-- The dot products of all sliding windows obey the same recurrence
as the sequence. Vanishing on the initial r rows therefore suffices. -/
theorem propagate_width (b : Nat → Nat) (r N d : Nat) (p : List Int) (len : p.length ≤ d+1)
    (recurs : Recurs b r (N + d))
    (initial : ∀ i < min r N, dot p (fun j => b (i+j)) = 0) :
    ∀ i < N, dot p (fun j => b (i+j)) = 0 := by
  obtain ⟨q, c, ne, clen, step⟩ := recurs
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases early : i < r
    · exact initial i (by omega)
    let g := fun j k => b (i-r+k+j)
    have row (j : Nat) (hj : j < p.length) :
        dot c (g j) = q * (b (i+j) : Int) := by
      have e := step (i-r+j) (by omega)
      rw [show i-r+j+r = i+j by omega] at e
      rw [e]
      have eg : g j = fun k => b (i-r+j+k) := by
        funext k
        unfold g
        rw [show i-r+k+j = i-r+j+k by omega]
      rw [eg]
    have old (k : Nat) (hk : k < c.length) : dot p (fun j => g j k) = 0 :=
      ih (i-r+k) (by omega) (by omega)
    have both := commute p c g
    rw [lin_scale p q (fun j => b (i+j)) _ row, lin_zero c _ old] at both
    exact (Int.mul_eq_zero.mp both).resolve_left ne

theorem propagate (b : Nat → Nat) (r N : Nat) (p : List Int) (len : p.length = 2*r+1)
    (recurs : Recurs b r (N + 2*r))
    (initial : ∀ i < r, dot p (fun j => b (i+j)) = 0) :
    ∀ i < N, dot p (fun j => b (i+j)) = 0 :=
  propagate_width b r N (2*r) p (Nat.le_of_eq len) recurs (fun i hi => initial i (by omega))

end CollatzHankelBox
