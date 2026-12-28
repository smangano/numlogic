import SmallMachine1494SymbolicExact
import SmallMachine1494SymbolicBranch
import SmallMachine1494SymbolicRate

/-!
# A regular certificate for 1494 would require exponential word growth

The branching-loop argument in Krieger, Rampersad and Shallit, Lemmas 3–4
(https://arxiv.org/pdf/0711.4990#page=2), is applied directly. On a shortest
accepted genuine path to a sufficiently large endpoint, three visits to
one reader state give successive loops u and v. Choose the cuts far enough
apart that the labels of v recover the entire row at either earlier cut.
Then uv = vu would allow deletion of u. Thus uv and vu give two distinct
loops of the same length. The counted words may include fictitious ones.

The separate bounded-product argument is in SmallMachine1494SymbolicProducts.
-/

namespace SmallMachine1494Symbolic.Recognizer
open SmallMachine1494Lift

variable {m : Nat} (D : Recognizer m)

/-- An eventual polynomial bound on the number of distinct accepted words
of each exact length. We quantify over arbitrary injective lists of words
so that no decidability hypothesis on final states is needed. -/
def PolynomialGrowth : Prop :=
  ∃ C d lo : Nat, ∀ n ≥ lo, ∀ N : Nat, ∀ f : Fin N → List Tag,
    Function.Injective f → (∀ i, (f i).length = n ∧ D.accepts (f i)) →
    N ≤ C * (n + 1)^d

/-- Exponential growth along one arithmetic progression of lengths. -/
def ExponentialGrowth : Prop :=
  ∃ A B : Nat, 0 < B ∧ ∀ k : Nat, ∃ f : Fin (2^k) → List Tag,
    Function.Injective f ∧ ∀ i, (f i).length = A + B*k ∧ D.accepts (f i)

theorem not_polynomial_of_exponential (h : D.ExponentialGrowth) :
    ¬ D.PolynomialGrowth := by
  obtain ⟨A,B,pos,rich⟩ := h
  rintro ⟨C,d,lo,poly⟩
  obtain ⟨k,large,gap⟩ := beat_polynomial_from A B C d lo
  obtain ⟨f,inj,ok⟩ := rich k
  have := Nat.le_mul_of_pos_left k pos
  exact Nat.not_lt_of_ge (poly (A+B*k) (by omega) _ f inj ok) gap

-- Mark a visit by its state and whether there was a previous visit.
-- A repeated mark must be two visits both marked as returning.
private theorem three_visits (q : Nat → Fin m) :
    ∃ i j k, i < j ∧ j < k ∧ k ≤ 2*m ∧ q i = q j ∧ q j = q k := by
  classical
  let seen (i : Nat) := ∃ h, h < i ∧ q h = q i
  let key (i : Nat) := 2*(q i).val + if seen i then 1 else 0
  have bd (i) : key i < 2*m := by
    have := (q i).isLt
    unfold key
    split <;> omega
  obtain ⟨j,k,lt,le,eq⟩ := collision _ key bd
  have same : q j = q k := by
    apply Fin.ext
    unfold key at eq
    split at eq <;> split at eq <;> omega
  have later : seen k := ⟨j,lt,same⟩
  have earlier : seen j := by
    unfold key at eq
    rw [if_pos later] at eq
    split at eq
    · assumption
    · omega
  obtain ⟨i,less,prev⟩ := earlier
  exact ⟨i,j,k,less,lt,le,prev,same⟩

private theorem split_cuts (w : List Tag) {i j : Nat} (lt : i ≤ j) :
    w.take i ++ (w.take j).drop i = w.take j := by
  have h := List.take_append_drop i (w.take j)
  rwa [List.take_take, Nat.min_eq_left lt] at h

-- At positions 1, 2, 4, ... the second interval is at least as long
-- as the whole prefix up to its left edge.
private theorem spaced {w : List Tag} (long : 2^(2*m) ≤ w.length) :
    ∃ a u v s : List Tag, w = a ++ u ++ v ++ s ∧ 0 < u.length ∧
      (a ++ u).length ≤ v.length ∧
      D.run (D.run D.start a) u = D.run D.start a ∧
      D.run (D.run D.start a) v = D.run D.start a := by
  obtain ⟨i,j,k,hij,hjk,hk,eq₁,eq₂⟩ := three_visits (fun i => D.run D.start (w.take (2^i)))
  have ij : 2^i < 2^j := Nat.pow_lt_pow_right (by decide) hij
  have jk : 2^j * 2 ≤ 2^k := by
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) hjk
  have kw : 2^k ≤ w.length := Nat.le_trans (Nat.pow_le_pow_right (by decide) hk) long
  have cut₁ := split_cuts w (Nat.le_of_lt ij)
  have cut₂ := split_cuts w (show 2^j ≤ 2^k by omega)
  refine ⟨w.take (2^i), (w.take (2^j)).drop (2^i), (w.take (2^k)).drop (2^j),
    w.drop (2^k), ?_, ?_, ?_, ?_, ?_⟩
  · rw [cut₁, cut₂, List.take_append_drop]
  · rw [List.length_drop, List.length_take]; omega
  · rw [cut₁, List.length_take, List.length_drop, List.length_take]; omega
  · rw [← run_append, cut₁]
    exact eq₁.symm
  · rw [eq₁, ← run_append, cut₂]
    exact eq₂.symm

-- If the loops commute, v is a prefix of uv. Read those same labels
-- starting at x and y. Their lengths suffice for equality, not just
-- congruence, because a high row can gain at most one bit per tick.
private theorem equal_rows {a u v : List Tag} {x y z : Nat}
    (pre : Path 0 a x) (first : Path x u y) (second : Path y v z)
    (space : (a ++ u).length ≤ v.length) (comm : u ++ v = v ++ u) : x = y := by
  have both : Path x (u ++ v) z := Path.append_iff.mpr ⟨y,first,second⟩
  rw [comm] at both
  obtain ⟨_,other,_⟩ := Path.append_iff.mp both
  have same := other.common_labels second
  have toY : Path 0 (a ++ u) y := Path.append_iff.mpr ⟨x,pre,first⟩
  have small {w : List Tag} {t : Nat} (p : Path 0 w t) (le : w.length ≤ v.length) :
      t < 2^v.length := by
    have lim := p.width_bound (n := 0) (by decide)
    rw [Nat.zero_add] at lim
    exact Nat.lt_of_lt_of_le lim (Nat.pow_le_pow_right (by decide) le)
  rwa [Nat.mod_eq_of_lt (small pre (by rw [List.length_append] at space; omega)),
    Nat.mod_eq_of_lt (small toY space)] at same

/-- Only a single sufficiently high genuine endpoint is needed.
There is no condition on the other words accepted by the reader. -/
theorem exponential_of_high {w : List Tag} {z : Nat}
    (acc : D.accepts w) (path : Path 0 w z) (high : 2^(2^(2*m)) ≤ z) :
    D.ExponentialGrowth := by
  induction w using WellFounded.induction (measure (List.length (α := Tag))).wf with
  | h w ih =>
    have long : 2^(2*m) ≤ w.length := by
      have bound := path.width_bound (n := 0) (by decide)
      rw [Nat.zero_add] at bound
      exact Nat.le_of_not_lt (fun lt => Nat.not_le_of_lt bound
        (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt lt)) high))
    obtain ⟨a,u,v,s,rfl,pos,space,backU,backV⟩ := D.spaced long
    obtain ⟨z',left,last⟩ := Path.append_iff.mp path
    obtain ⟨y,middle,second⟩ := Path.append_iff.mp left
    obtain ⟨x,pre,first⟩ := Path.append_iff.mp middle
    by_cases comm : u ++ v = v ++ u
    · have same := equal_rows pre first second space comm
      apply ih (a ++ v ++ s)
      · change (a ++ v ++ s).length < (a ++ u ++ v ++ s).length
        simp only [List.length_append]
        omega
      · simp only [accepts, run_append, backU] at acc ⊢
        exact acc
      · exact Path.append_iff.mpr ⟨_, Path.append_iff.mpr ⟨x,pre,same.symm ▸ second⟩, last⟩
    · have live : D.live (D.run D.start a) := by
        refine ⟨s, ?_⟩
        simp only [accepts, run_append, backU, backV] at acc
        exact acc
      exact D.exponential_of_loops ⟨a,rfl⟩ live
        (u := u ++ v) (v := v ++ u) (by rw [run_append, backU, backV])
        (by rw [run_append, backV, backU])
        (by simp only [List.length_append, Nat.add_comm]) comm

theorem certificate_exponential (c : Certificate D.accepts) : D.ExponentialGrowth := by
  obtain ⟨_,_,acc,path,high⟩ := c.large (2^(2*m))
  exact D.exponential_of_high acc path high

theorem no_polynomial_certificate (poly : D.PolynomialGrowth) :
    ¬ Certificate D.accepts :=
  fun c => D.not_polynomial_of_exponential (D.certificate_exponential c) poly

end SmallMachine1494Symbolic.Recognizer
