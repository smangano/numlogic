import CollatzTernaryHistory

/-!
# An expanding subfamily with two possible orders per pair

Group consecutive odd gaps in aligned pairs. Require each pair to be
(1,2) or (2,1), independently. At pair boundaries set w = (x+5)/2.
Then 8 w' = 9 w + e, with e either 0 or 1. This condition is exact.
An infinite path would give exponential growth and strong restrictions
on additive relations among its integer states.
-/

namespace CollatzBalancedPairs

open CollatzTernaryHistory CollatzDescent CollatzDyadicGuard CollatzTwoUnit

/-- A digit of zero codes (1,2), and a digit of one codes (2,1). -/
def Aligned (a e : Nat → Nat) (n : Nat) : Prop :=
  ∀ i < n, e i ≤ 1 ∧ a (2*i) = 1 + e i ∧ a (2*i+1) + e i = 2

structure Path (w e : Nat → Nat) (n : Nat) : Prop where
  start : 3 ≤ w 0
  bit : ∀ i < n, e i ≤ 1
  link : ∀ i < n, 8 * w (i+1) = 9 * w i + e i

/-- Only two of the eight input residues are admitted. In either case
the next value is the upper integer rounding of 9u/8. -/
theorem rows (u v : Nat) :
    (∃ d ≤ 1, 8*v = 9*u+d) ↔
      (u%8 = 0 ∨ u%8 = 7) ∧ v = (9*u+7)/8 := by
  constructor
  · rintro ⟨d, hd, eq⟩
    refine ⟨?_, by omega⟩
    rcases (show d = 0 ∨ d = 1 by omega) with h | h
    · left
      rw [show u = 8*(v-u) by omega]
      simp
    · right
      rw [show u = 8*(v-u-1)+7 by omega]
      omega
  · rintro ⟨h, eq⟩
    rcases h with h | h
    · exact ⟨0, by decide, by omega⟩
    · exact ⟨1, by decide, by omega⟩

variable {y a w e : Nat → Nat} {n : Nat}

theorem of_trace (tr : Trace false y a (2*n)) (al : Aligned a e n) :
    Path (fun i => (y (2*i)+5)/2) e n := by
  constructor
  · have := tr.odd 0 (by omega)
    simp only [Nat.mul_zero]
    omega
  · exact fun i hi => (al i hi).1
  · intro i hi
    have h := tr.link (2*i) (by omega)
    have k := tr.link (2*i+1) (by omega)
    have o := tr.odd (2*i) (by omega)
    have p := tr.odd (2*i+2) (by omega)
    obtain ⟨bit, first, last⟩ := al i hi
    change 2^a (2*i) * y (2*i+1) = 3 * y (2*i) + 1 at h
    change 2^a (2*i+1) * y (2*i+2) = 3 * y (2*i+1) + 1 at k
    rw [Nat.mul_succ]
    rcases (show e i = 0 ∨ e i = 1 by omega) with d | d
    · rw [show a (2*i) = 1 by omega] at h
      rw [show a (2*i+1) = 2 by omega] at k
      omega
    · rw [show a (2*i) = 2 by omega] at h
      rw [show a (2*i+1) = 1 by omega] at k
      omega

theorem aligned_clocks (al : Aligned a e n) (i : Nat) (hi : i ≤ n) :
    clocks a (2*i) = 3*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨_, h, k⟩ := al i hi
    rw [Nat.mul_succ, clocks, clocks, ih (by omega)]
    omega

theorem Path.rise (h : Path w e n) (i : Nat) (hi : i ≤ n) :
    3+i ≤ w i := by
  induction i with
  | zero => exact h.start
  | succ i ih =>
    have := h.link i hi
    specialize ih (by omega)
    omega

/-- The converse, including both intermediate parities. The paired
machine G starts at 3x−2 and returns to that pairing at clock three. -/
theorem realize_pair (u v d : Nat) (hu : 3 ≤ u) (bit : d ≤ 1)
    (link : 8*v = 9*u+d) :
    let x := 2*u-5
    run step x 1 % 2 + d = 1 ∧ run step x 2 % 2 = d ∧
    run step x 3 + 5 = 2*v ∧ run neighbor (3*x-2) 3 + 17 = 6*v := by
  let x := 2*u-5
  have xeq : x + 5 = 2*u := by unfold x; omega
  have odd : step x = (3*x+1)/2 := by rw [step, if_neg (by omega)]
  change run step x 1 % 2 + d = 1 ∧ run step x 2 % 2 = d ∧
    run step x 3 + 5 = 2*v ∧ run neighbor (3*x-2) 3 + 17 = 6*v
  rcases (show d = 0 ∨ d = 1 by omega) with digit | digit
  · have t2 : step (step x) = (3 * step x+1)/2 := by
      rw [step, if_neg (by omega)]
    have t3 : step (step (step x)) = step (step x)/2 := by
      rw [step, if_pos (by omega)]
    have g1 : neighbor (3*x-2) = (3*(3*x-2)+5)/2 := by
      rw [neighbor, if_pos (by omega), step, if_neg (by omega)]; omega
    have g2 : neighbor (neighbor (3*x-2)) = (3*neighbor (3*x-2)+1)/2 := by
      rw [neighbor, if_neg (by omega), step, if_neg (by omega)]
    have g3 : neighbor (neighbor (neighbor (3*x-2))) = neighbor (neighbor (3*x-2))/2 := by
      rw [neighbor, if_neg (by omega), step, if_pos (by omega)]
    simp only [run]
    omega
  · have t2 : step (step x) = step x/2 := by
      rw [step, if_pos (by omega)]
    have t3 : step (step (step x)) = (3 * step (step x)+1)/2 := by
      rw [step, if_neg (by omega)]
    have g1 : neighbor (3*x-2) = (3*(3*x-2)+1)/2 := by
      rw [neighbor, if_neg (by omega), step, if_neg (by omega)]
    have g2 : neighbor (neighbor (3*x-2)) = neighbor (3*x-2)/2 := by
      rw [neighbor, if_neg (by omega), step, if_pos (by omega)]
    have g3 : neighbor (neighbor (neighbor (3*x-2))) = (3*neighbor (neighbor (3*x-2))+5)/2 := by
      rw [neighbor, if_pos (by omega), step, if_neg (by omega)]; omega
    simp only [run]
    omega

private theorem run_add (f : Nat → Nat) (x t u : Nat) :
    run f x (t+u) = run f (run f x t) u := by
  induction t generalizing x with
  | zero => simp [run]
  | succ t ih => rw [Nat.succ_add, run, ih]; rfl

/-- The integer recurrence gives actual shortcut orbits of both machines. -/
theorem Path.realize (h : Path w e n) (i : Nat) (hi : i ≤ n) :
    run step (2*w 0-5) (3*i) + 5 = 2*w i ∧
    run neighbor (6*w 0-17) (3*i) + 17 = 6*w i := by
  induction i with
  | zero =>
    have := h.start
    simp only [run]
    omega
  | succ i ih =>
    obtain ⟨t,g⟩ := ih (by omega)
    have lo := h.rise i (by omega)
    obtain ⟨_,_,t',g'⟩ := realize_pair (w i) (w (i+1)) (e i)
      (by omega) (h.bit i hi) (h.link i hi)
    rw [Nat.mul_succ, run_add, run_add, show run step (2*w 0-5) (3*i) = 2*w i-5 by omega,
      show run neighbor (6*w 0-17) (3*i) = 3*(2*w i-5)-2 by omega]
    exact ⟨t',g'⟩

/-- Every admissible block has the same exponential rate. The upper
and lower comparison sequences differ by just one in the initial value. -/
theorem Path.growth (h : Path w e n) (t i : Nat) (hi : t+i ≤ n) :
    9^i * w t ≤ 8^i * w (t+i) ∧ 8^i * (w (t+i)+1) ≤ 9^i * (w t+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨lo,up⟩ := ih (by omega)
    have eq := h.link (t+i) hi
    have bit := h.bit (t+i) hi
    rw [← Nat.add_assoc t i 1, Nat.pow_succ' (m := 9), Nat.pow_succ 8, Nat.mul_assoc, Nat.mul_assoc,
      Nat.mul_assoc, Nat.mul_assoc]
    constructor
    · apply Nat.le_trans (Nat.mul_le_mul_left 9 lo)
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    · apply Nat.le_trans _ (Nat.mul_le_mul_left 9 up)
      rw [Nat.mul_left_comm 9]
      exact Nat.mul_le_mul_left _ (by omega)

/-! ## Additive rigidity of the integer states

Every two sums of at most seven states with the same value would
propagate as equal sums under all forward shifts. The digit sums lie
between zero and seven, so their congruence modulo eight is equality.
The growth estimate then forces an exact relation among powers of 9/8.
-/

def total (f : Nat → Nat) (t : Nat) (A : List Nat) : Nat :=
  (A.map (fun i => f (t+i))).sum

private theorem bit_sum (h : ∀ n, Path w e n) (A : List Nat) (t : Nat) :
    total e t A ≤ A.length := by
  induction A with
  | nil => simp [total]
  | cons i A ih =>
    have he := (h (t+i+1)).bit (t+i) (by omega)
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem links (h : ∀ n, Path w e n) (A : List Nat) (t : Nat) :
    8 * total w (t+1) A = 9 * total w t A + total e t A := by
  induction A with
  | nil => simp [total]
  | cons i A ih =>
    have eq := (h (t+i+1)).link (t+i) (by omega)
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [show t+1+i=t+i+1 by omega]
    omega

theorem shift_equal (h : ∀ n, Path w e n) {A B : List Nat}
    (la : A.length ≤ 7) (lb : B.length ≤ 7) (eq : total w 0 A = total w 0 B) (t : Nat) :
    total w t A = total w t B := by
  induction t with
  | zero => exact eq
  | succ t ih =>
    have := links h A t
    have := links h B t
    have := bit_sum h A t
    have := bit_sum h B t
    omega

private def coeff (m : Nat) (A : List Nat) : Nat :=
  (A.map fun i => 8^(m-i) * 9^i).sum

private theorem estimate (h : ∀ n, Path w e n) (m t : Nat) (A : List Nat)
    (bound : ∀ i ∈ A, i ≤ m) :
    coeff m A * w t ≤ 8^m * total w t A ∧
    8^m * total w t A ≤ coeff m A * (w t + 1) := by
  induction A with
  | nil => simp [coeff, total]
  | cons i A ih =>
    obtain ⟨lo,up⟩ := ih (fun j hj => bound j (List.mem_cons_of_mem i hj))
    have hi := bound i List.mem_cons_self
    obtain ⟨loi,upi⟩ := (h (t+i)).growth t i (Nat.le_refl _)
    have mul : 8^(m-i)*8^i = 8^m := by rw [← Nat.pow_add, Nat.sub_add_cancel hi]
    have upi' := Nat.le_trans (Nat.mul_le_mul_left (8^i)
      (Nat.le_add_right (w (t+i)) 1)) upi
    have L := Nat.mul_le_mul_left (8^(m-i)) loi
    have U := Nat.mul_le_mul_left (8^(m-i)) upi'
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, mul] at L U
    simp only [total, coeff, List.map_cons, List.sum_cons] at lo up ⊢
    rw [Nat.add_mul, Nat.mul_add, Nat.add_mul]
    exact ⟨Nat.add_le_add L lo, Nat.add_le_add U up⟩

private theorem coeff_eq (h : ∀ n, Path w e n) {A B : List Nat}
    (la : A.length ≤ 7) (lb : B.length ≤ 7) (eq : total w 0 A = total w 0 B)
    (m : Nat) (ba : ∀ i ∈ A, i ≤ m) (bb : ∀ i ∈ B, i ≤ m) :
    coeff m A = coeff m B := by
  let t := coeff m A + coeff m B
  have ht := (h t).rise t (Nat.le_refl _)
  have ea := estimate h m t A ba
  have eb := estimate h m t B bb
  rw [shift_equal h la lb eq t] at ea
  have aux {u v z : Nat} (big : u+v < w t) (L : u * w t ≤ z)
      (U : z ≤ v * (w t + 1)) : u ≤ v := by
    apply Nat.le_of_not_gt
    intro gt
    have cmp := Nat.mul_le_mul_right (w t) gt
    rw [Nat.succ_mul] at cmp
    rw [Nat.mul_add, Nat.mul_one] at U
    omega
  exact Nat.le_antisymm (aux (by omega) ea.1 eb.2) (aux (by omega) eb.1 ea.2)

private theorem top (m : Nat) (A : List Nat) (bound : ∀ i ∈ A, i ≤ m) :
    coeff m A % 8 = A.count m % 8 := by
  induction A with
  | nil => simp [coeff]
  | cons i A ih =>
    specialize ih (fun j hj => bound j (List.mem_cons_of_mem i hj))
    have hi := bound i List.mem_cons_self
    change (8^(m-i)*9^i + coeff m A) % 8 = _
    rw [Nat.add_mod, ih, List.count_cons]
    by_cases he : i = m
    · subst i
      have one : 9^m % 8 = 1 := by rw [Nat.pow_mod]; simp
      simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul, one, beq_self_eq_true,
        ↓reduceIte]
      omega
    · have pos : 0 < m-i := by omega
      obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      rw [hb, Nat.pow_succ', Nat.mul_assoc, Nat.mul_mod_right]
      simp [he]

/-- Two sums of at most seven terms cannot agree when a largest index
is confined to one side. Repeated indices are allowed. Applying this
after cancellation gives uniqueness of multisets of at most seven terms. -/
theorem no_relation (h : ∀ n, Path w e n) {A B : List Nat}
    (la : A.length ≤ 7) (lb : B.length ≤ 7)
    (m : Nat) (mem : m ∈ A) (ba : ∀ i ∈ A, i ≤ m) (bb : ∀ i ∈ B, i < m) :
    total w 0 A ≠ total w 0 B := by
  intro eq
  have bound : ∀ i ∈ B, i ≤ m := by intro i hi; exact Nat.le_of_lt (bb i hi)
  have same := congrArg (fun z => z%8) (coeff_eq h la lb eq m ba bound)
  change coeff m A % 8 = coeff m B % 8 at same
  rw [top m A ba, top m B bound] at same
  have absent : m ∉ B := fun hm => Nat.lt_irrefl m (bb m hm)
  have pos := List.count_pos_iff.mpr mem
  have le := List.count_le_length (a := m) (l := A)
  rw [List.count_eq_zero_of_not_mem absent] at same
  omega

private theorem perm_total {A B : List Nat} (p : A.Perm B) (w : Nat → Nat) :
    total w 0 A = total w 0 B := by
  induction p with
  | nil => rfl
  | cons i _ ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
  | swap => simp only [total, List.map_cons, List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- On any infinite path the w-values form a B₇ sequence. Even sums
with unequal numbers of terms cannot agree when each uses at most seven. -/
theorem unique_sums (h : ∀ n, Path w e n) {A B : List Nat}
    (la : A.length ≤ 7) (lb : B.length ≤ 7) (eq : total w 0 A = total w 0 B) :
    A.Perm B := by
  generalize hx : A.length = k
  induction k generalizing A B with
  | zero =>
    have empty : A = [] := List.length_eq_zero_iff.mp hx
    subst A
    cases B with
    | nil => exact List.Perm.nil
    | cons i B =>
      have := (h i).rise i (Nat.le_refl _)
      simp only [total, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons,
        Nat.zero_add] at eq
      omega
  | succ k ih =>
    cases hm : (A ++ B).max? with
    | none =>
      have := List.max?_eq_none_iff.mp hm
      simp only [List.append_eq_nil_iff] at this
      rw [this.1, this.2]
    | some m =>
      obtain ⟨mem, bound⟩ := List.max?_eq_some_iff.mp hm
      have ba : ∀ i ∈ A, i ≤ m := fun i hi => bound i (List.mem_append_left B hi)
      have bb : ∀ i ∈ B, i ≤ m := fun i hi => bound i (List.mem_append_right A hi)
      have both : m ∈ A ∧ m ∈ B := by
        rcases List.mem_append.mp mem with ma | mb
        · refine ⟨ma, ?_⟩
          apply Classical.byContradiction
          intro absent
          apply no_relation h la lb m ma ba _ eq
          intro i hi
          exact Nat.lt_of_le_of_ne (bb i hi) (fun same => absent (same ▸ hi))
        · refine ⟨?_, mb⟩
          apply Classical.byContradiction
          intro absent
          apply no_relation h lb la m mb bb _ eq.symm
          intro i hi
          exact Nat.lt_of_le_of_ne (ba i hi) (fun same => absent (same ▸ hi))
      have pa := List.perm_cons_erase both.1
      have pb := List.perm_cons_erase both.2
      rw [perm_total pa w, perm_total pb w] at eq
      have rest : total w 0 (A.erase m) = total w 0 (B.erase m) := Nat.add_left_cancel eq
      apply pa.trans
      apply List.Perm.trans _ pb.symm
      apply List.Perm.cons
      exact ih (by rw [List.length_erase_of_mem both.1]; omega)
        (by rw [List.length_erase_of_mem both.2]; omega) rest
        (by rw [List.length_erase_of_mem both.1]; omega)

end CollatzBalancedPairs
