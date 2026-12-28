import SmallMachine1494LookaheadDepth

/-!
# A common lookahead bound gives a single boundary policy at all depths

Apply Kőnig's finite-alphabet diagonal argument to the countably many
policy entries (past, visible future, bit position). This compactness
step concerns one fixed choice of the two blocks and of the window.
No bound on the memory of a policy is imposed or concluded.
-/

namespace SmallMachine1494Symbolic.Delay
open SmallMachineSlow SmallMachine1494Lift TwoLoops

private def number : List Bool → Nat
  | [] => 0
  | false :: xs => 2 * number xs + 1
  | true :: xs => 2 * number xs + 2

private theorem number_inj : Function.Injective number := by
  intro p t eq
  induction p generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons a t => cases a <;> simp only [number] at eq <;> omega
  | cons b p ih =>
    cases t with
    | nil => cases b <;> simp only [number] at eq <;> omega
    | cons a t =>
      cases b <;> cases a <;> simp only [number] at eq
      · rw [ih (show number p = number t by omega)]
      · omega
      · omega
      · rw [ih (show number p = number t by omega)]

private def pair (i j : Nat) := (i+j)*(i+j)+i

private theorem pair_lt {a b i j : Nat} (h : a+b < i+j) : pair a b < pair i j := by
  have e := Nat.mul_le_mul h h
  rw [Nat.succ_mul, Nat.mul_succ] at e
  unfold pair
  omega

private theorem pair_inj {a b i j : Nat} (h : pair a b = pair i j) :
    a = i ∧ b = j := by
  have n := Nat.not_lt_of_ge (Nat.le_of_eq h)
  have m := Nat.not_lt_of_ge (Nat.le_of_eq h.symm)
  have e : a+b = i+j := Nat.le_antisymm
    (Nat.le_of_not_gt (fun g => n (pair_lt g)))
    (Nat.le_of_not_gt (fun g => m (pair_lt g)))
  unfold pair at h
  rw [e] at h
  omega

private abbrev Address := List Bool × List Bool × Nat
private def index (x : Address) :=
  pair (pair (number x.1) (number x.2.1)) x.2.2

private theorem index_inj : Function.Injective index := by
  rintro ⟨p,t,i⟩ ⟨q,r,j⟩ eq
  obtain ⟨g,hi⟩ := pair_inj eq
  obtain ⟨hp,ht⟩ := pair_inj g
  exact Prod.ext (number_inj hp) (Prod.ext (number_inj ht) hi)

private theorem decoder : ∃ f : Nat → Address, ∀ x, f (index x) = x := by
  classical
  refine ⟨fun n => if h : ∃ x, index x = n then h.choose else ([],[],0), ?_⟩
  intro x
  have e : ∃ y, index y = index x := ⟨x,rfl⟩
  dsimp only
  rw [dif_pos e]
  exact index_inj e.choose_spec

private theorem below (p t : List Bool) {i d : Nat} (h : i < d) :
    index (p,t,i) < index (p,t,d) := pair_lt (Nat.add_lt_add_left h _)

/-- Different policies may be used in the premise. The conclusion
selects the same boundary bits at every cut for all finite depths. -/
theorem uniform_iff {k : Nat} {u v : List Tag} :
    (∀ d, Ahead d k u v) ↔ ∃ F, ∀ d, Legal d k u v F := by
  constructor
  · intro each
    obtain ⟨f,inv⟩ := decoder
    obtain ⟨G,hG⟩ := Classical.axiomOfChoice each
    let x (n i : Nat) := G n (f i).1 (f i).2.1 (f i).2.2
    obtain ⟨b,_,limit⟩ := finite_diagonal x (fun _ _ => (0 : Fin 1))
    let F : Policy := fun p t i => b (index (p,t,i))
    refine ⟨F, fun d p a t len => ?_⟩
    let left := (a :: t).take k
    let right := p ++ [a]
    let L := max (index (p,left,d)) (index (right,t,d))
    obtain ⟨n,large,agree⟩ := limit L d
    have same (q r : List Bool) (h : index (q,r,d) ≤ L) :
        ∀ i < d, G n q r i = F q r i := by
      intro i hi
      have ok := (agree (index (q,r,i)) (Nat.lt_of_lt_of_le (below q r hi) h)).1
      simpa only [x,inv,F] using ok
    exact (hG n p a t len).restrict large
      (same p left (Nat.le_max_left _ _)) (same right t (Nat.le_max_right _ _))
  · rintro ⟨F,works⟩ d
    exact ⟨F, works d⟩

theorem growing_iff_no_policy {u v : List Tag} :
    Growing u v ↔ (∀ d, ∃ k, Ahead d k u v) ∧
      ¬ ∃ k F, ∀ d, Legal d k u v F := by
  simp only [growing_iff, uniform_iff]

end SmallMachine1494Symbolic.Delay
