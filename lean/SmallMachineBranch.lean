import Std

/-!
# A branching bound for clean difference steps

The four possible labels do not support a full four-way tree. Of the
two extreme children of a small difference, at least one must be large.
Large differences have at most three children. We count paths, allowing
multiplicities even when different paths give the same endpoint.
-/
namespace SmallMachineBranch

variable {Q z w : Int}

def Step (Q z w : Int) : Prop :=
  ∃ c : Int, 4*w=3*z+2*Q*c ∧ (-2≤c ∧ c≤2) ∧ (0≤z → c≤1) ∧
    (z≤0 → -1≤c) ∧ (2*Q≤3*z → c≤0) ∧ (3*z≤ -2*Q → 0≤c)

def weight (Q z : Int) : Nat := if -2*Q<3*z ∧ 3*z<2*Q then 5 else 4

def total (Q : Int) (L : List Int) := (L.map (weight Q)).sum

private def labels (Q z : Int) : List Int :=
  if 0 < z then
    if 3*z < 2*Q then [-2,-1,0,1] else [-2,-1,0]
  else if z < 0 then
    if -2*Q < 3*z then [-1,0,1,2] else [0,1,2]
  else [-1,0,1]

private def images (Q z : Int) := (labels Q z).map (fun c => 3*z+2*Q*c)

def children (Q z : Int) : List Int :=
  ((images Q z).filter fun t => t%4=0).map (· / 4)

private theorem legal (hQ : 0<Q) (c : Int) :
    c∈labels Q z ↔ (-2≤c ∧ c≤2) ∧ (0≤z → c≤1) ∧
      (z≤0 → -1≤c) ∧ (2*Q≤3*z → c≤0) ∧ (3*z≤ -2*Q → 0≤c) := by
  unfold labels
  (repeat' split) <;> simp <;> omega

theorem mem_children (hQ : 0<Q) : w∈children Q z ↔ Step Q z w := by
  simp only [children,images,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨t,⟨⟨c,p,rfl⟩,g⟩,rfl⟩
    rw [decide_eq_true_eq] at g
    exact ⟨c,by omega,(legal hQ _).mp p⟩
  · rintro ⟨c,h,p⟩
    exact ⟨4*w,⟨⟨c,(legal hQ _).mpr p,h.symm⟩,by simp⟩,by omega⟩

theorem bounds (Q z : Int) : 4≤weight Q z ∧ weight Q z≤5 := by
  unfold weight
  split <;> omega

private theorem large {Q a b : Int} (h : b=a+6*Q) :
    weight Q (a/4) + weight Q (b/4) ≤ 9 := by
  unfold weight
  (repeat' split) <;> omega

private theorem trim (Q : Int) (L : List Int) :
    total Q ((L.filter fun t => t%4=0).map (·/4)) ≤ total Q (L.map (·/4)) := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    unfold total at *
    by_cases p : a%4=0
    · simp [p] at ih ⊢; exact ih
    · simp [p] at ih ⊢; omega

theorem potential (_hQ : 0<Q) (z : Int) :
    total Q (children Q z) ≤ if -2*Q<3*z ∧ 3*z<2*Q then 19 else 15 := by
  unfold children
  apply Nat.le_trans (trim _ _)
  have a := (bounds Q ((3*z+ -(2*Q))/4)).2
  have b := (bounds Q ((3*z)/4)).2
  have c := (bounds Q ((3*z+2*Q)/4)).2
  have d := (bounds Q ((3*z+2*Q*(-2))/4)).2
  have e := (bounds Q ((3*z+2*Q*2)/4)).2
  have f := large (Q:=Q) (a:=3*z+2*Q*(-2)) (b:=3*z+2*Q) (by omega)
  have g := large (Q:=Q) (a:=3*z+ -(2*Q)) (b:=3*z+2*Q*2) (by omega)
  unfold total images labels
  (repeat' split) <;> simp <;> omega

theorem budget (hQ : 0<Q) (z : Int) :
    5*total Q (children Q z) ≤ 19*weight Q z := by
  have h := potential hQ z
  unfold weight
  split at h <;> split <;> omega

/-- Endpoints of all paths, counted once per path. -/
def outputs (Q z : Int) : Nat → List Int
  | 0 => [z]
  | n+1 => (outputs Q z n).flatMap (children Q)

inductive Walk (Q z : Int) : Nat → Int → Prop
  | nil : Walk Q z 0 z
  | snoc {n : Nat} {v w : Int} : Walk Q z n v → Step Q v w → Walk Q z (n+1) w

theorem exact_outputs (hQ : 0<Q) (n : Nat) :
    w∈outputs Q z n ↔ Walk Q z n w := by
  induction n generalizing w with
  | zero =>
    rw [outputs,List.mem_singleton]
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | succ n ih =>
    rw [outputs,List.mem_flatMap]
    constructor
    · rintro ⟨v,p,q⟩
      exact .snoc (ih.mp p) ((mem_children hQ).mp q)
    · intro h
      cases h with
      | snoc p q => exact ⟨_,ih.mpr p,(mem_children hQ).mpr q⟩

theorem list_budget (hQ : 0<Q) (L : List Int) :
    5*total Q (L.flatMap (children Q)) ≤ 19*total Q L := by
  induction L with
  | nil => simp [total]
  | cons a t ih =>
    have g := budget hQ a
    unfold total at *
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega

theorem iterate (hQ : 0<Q) (z : Int) (n : Nat) :
    5^n * total Q (outputs Q z n) ≤ 19^n * weight Q z := by
  induction n with
  | zero => simp [total,outputs]
  | succ n ih =>
    rw [outputs,Nat.pow_succ,Nat.mul_assoc,Nat.pow_succ',Nat.mul_assoc]
    have h := Nat.mul_le_mul_left (5^n) (list_budget hQ (outputs Q z n))
    rw [Nat.mul_left_comm (5^n) 19] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left 19 ih)

theorem lower (Q : Int) (L : List Int) : 4*L.length ≤ total Q L := by
  induction L with
  | nil => simp [total]
  | cons a t ih =>
    have := (bounds Q a).1
    unfold total at *
    rw [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem count (hQ : 0<Q) (z : Int) (n : Nat) :
    4 * 5^n * (outputs Q z n).length ≤ 5 * 19^n := by
  have g := Nat.mul_le_mul_left (5^n) (lower Q (outputs Q z n))
  rw [Nat.mul_left_comm] at g
  rw [Nat.mul_assoc,Nat.mul_comm 5 (19^n)]
  exact Nat.le_trans g (Nat.le_trans (iterate hQ z n)
    (Nat.mul_le_mul_left (19^n) (bounds Q z).2))

theorem cover (hQ : 0<Q) (z : Int) (n : Nat) :
    ∃ L : List Int, 4*5^n*L.length ≤ 5*19^n ∧ ∀ y, Walk Q z n y → y∈L :=
  ⟨outputs Q z n,count hQ z n,fun _ h => (exact_outputs hQ n).mpr h⟩

end SmallMachineBranch
