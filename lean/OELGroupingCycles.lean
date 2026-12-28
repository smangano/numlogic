import Std

/-! Integer potentials for finite directed graphs, with parallel edges allowed.
For the slope `p/q`, an edge of gain `d` is given weight `q*d - p`.
Then a positive closed walk is precisely a violation of the cycle-mean test. -/

namespace OELGrouping.Cycles

variable {V : Type} {E : V → Int → V → Prop}

/-- The weight of a walk is the sum of its edge weights. -/
inductive Walk (E : V → Int → V → Prop) : V → V → Int → Prop where
  | nil (v : V) : Walk E v v 0
  | cons {a b c : V} {w u : Int} : E a w b → Walk E b c u → Walk E a c (w + u)

def NoPositiveCycle (E : V → Int → V → Prop) : Prop :=
  ∀ ⦃a w⦄, Walk E a a w → w ≤ 0

def Potential (E : V → Int → V → Prop) (p : V → Int) : Prop :=
  ∀ ⦃a w b⦄, E a w b → w + p b ≤ p a

theorem Potential.bound {p : V → Int} (hp : Potential E p)
    {a b : V} {w : Int} (walk : Walk E a b w) : w + p b ≤ p a := by
  induction walk with
  | nil => simp
  | cons e _ ih => have := hp e; omega

theorem Potential.noPositiveCycle {p : V → Int} (hp : Potential E p) :
    NoPositiveCycle E := by
  intro a w walk
  have := hp.bound walk
  omega

/-- Starting with a nonpositive balance, keep a list covering all vertices
that can be reached at a positive balance. Each first crossing of zero costs
at most W. Resetting the balance there removes the new vertex from the list,
because returning there with positive balance would be a positive cycle. -/
private theorem bounded {W : Int} (cycles : NoPositiveCycle E)
    (hW : 0 ≤ W) (ceiling : ∀ ⦃a w b⦄, E a w b → w ≤ W)
    {a b : V} {w : Int} (walk : Walk E a b w) (vs : List V) (r : Int) (hr : r ≤ 0)
    (cover : ∀ ⦃z u⦄, Walk E a z u → 0 < r + u → z ∈ vs) :
    r + w ≤ vs.length * W := by
  classical
  induction walk generalizing vs r with
  | nil =>
    have := Int.mul_nonneg (Int.natCast_nonneg vs.length) hW
    omega
  | @cons a b c w u e _ ih =>
    by_cases pos : 0 < r + w
    · have mem : b ∈ vs := cover (Walk.cons e (.nil b)) (by omega)
      have step := ih (vs.erase b) 0 (by omega) (by
        intro z v path hv
        have hne : z ≠ b := by
          rintro rfl
          have := cycles path
          omega
        exact (List.mem_erase_of_ne hne).mpr (cover (.cons e path) (by omega)))
      have len : (vs.length : Int) = ((vs.erase b).length : Int) + 1 := by
        rw [List.length_erase_of_mem mem]
        have := List.ne_nil_of_mem mem
        have : vs.length ≠ 0 := by simpa
        omega
      rw [len, Int.add_mul, Int.one_mul]
      have := ceiling e
      omega
    · exact (Int.add_assoc r w u) ▸ ih vs (r + w) (by omega) (by
        intro z v path hv
        exact cover (.cons e path) (by omega))

private theorem peak (P : Int → Prop) (hz : P 0)
    (n : Nat) (h : ∀ z, P z → z ≤ n) : ∃ z, P z ∧ ∀ y, P y → y ≤ z := by
  induction n with
  | zero => exact ⟨0, hz, h⟩
  | succ n ih =>
    by_cases hit : P (n.succ : Int)
    · exact ⟨_, hit, h⟩
    apply ih
    intro z hz
    have := h z hz
    have : z ≠ (n.succ : Int) := by rintro rfl; contradiction
    omega

/-- An integer potential exists iff every closed walk is nonpositive.
The transient costs at most (number of vertices minus one) times the
maximum nonnegative edge weight. There is no connectivity assumption. -/
theorem cycle_iff (vs : List V) (cover : ∀ v, v ∈ vs)
    (W : Int) (hW : 0 ≤ W) (ceiling : ∀ ⦃a w b⦄, E a w b → w ≤ W) :
    NoPositiveCycle E ↔
    ∃ p, Potential E p ∧ ∀ v, 0 ≤ p v ∧ p v ≤ ((vs.length - 1 : Nat) : Int) * W := by
  classical
  refine ⟨fun cycles => ?_, fun ⟨_, hp, _⟩ => hp.noPositiveCycle⟩
  let B := ((vs.length - 1 : Nat) : Int) * W
  have nonneg : 0 ≤ B := Int.mul_nonneg (by omega) hW
  have bounds {a b : V} {w : Int} (walk : Walk E a b w) : w ≤ B := by
    have h := bounded cycles hW ceiling walk (vs.erase a) 0 (by omega) (by
      intro z u path hu
      have hne : z ≠ a := by
        rintro rfl
        have := cycles path
        omega
      exact (List.mem_erase_of_ne hne).mpr (cover z))
    rw [Int.zero_add, List.length_erase_of_mem (cover a)] at h
    exact h
  have maxima (v : V) :=
    peak (fun w => ∃ u, Walk E v u w) ⟨v, .nil _⟩ B.toNat (by
      rintro z ⟨_, walk⟩
      rw [Int.toNat_of_nonneg nonneg]
      exact bounds walk)
  refine ⟨fun v => Classical.choose (maxima v), ?_, ?_⟩
  · intro a w b e
    obtain ⟨c, walk⟩ := (Classical.choose_spec (maxima b)).1
    exact (Classical.choose_spec (maxima a)).2 _ ⟨c, .cons e walk⟩
  · intro v
    obtain ⟨⟨u, walk⟩, maximal⟩ := Classical.choose_spec (maxima v)
    exact ⟨maximal _ ⟨v, .nil _⟩, bounds walk⟩

end OELGrouping.Cycles
