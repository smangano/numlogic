import CollatzOrderJump
import CollatzRepeatOrder

/-!
# The difference between sublinear order and a sublinear subsequence

For these two maps even an eventual half-length bound is equivalent to
repetition of the integer orbit. A single cheap prefix of a nonrepeating
orbit forces a later prefix of nearly maximal order.
-/

namespace CollatzOrderDichotomy

open CollatzHankelBox CollatzHankelGrowth CollatzRepeatOrder CollatzOrderJump
open CollatzTernaryHistory

def Repeats (g : Bool) (x : Nat) : Prop :=
  ∃ i j, i < j ∧ state g x i = state g x j

def Sublinear (b : Nat → Nat) : Prop :=
  ∀ D : Nat, ∃ N, ∀ n ≥ N, ∃ r, D*r ≤ n ∧ Recurs b r n

def Half (b : Nat → Nat) : Prop :=
  ∃ N, ∀ n ≥ N, ∃ r, 2*r ≤ n ∧ Recurs b r n

def Bounded (b : Nat → Nat) : Prop :=
  ∃ r, ∀ n, Recurs b r n

/-- A certificate of fixed order r through a sufficiently long prefix
forces a state collision within that same prefix. -/
theorem long_prefix (g : Bool) (x w r n : Nat) (width : x < 2^w)
    (recurs : Recurs (forcing g x) r n)
    (long : 16*r+3+w+2^(18*r+5) ≤ n) : Repeats g x := by
  let a := 16*r + 3 + w
  let H := 2^(18*r+5)
  let f := fun t => state g x (a+t)
  have cap (t : Nat) (ht : t < H+1) : f t < H := by
    have enough : a+t ≤ n := by unfold a; unfold H at ht; omega
    obtain ⟨q,c,nz,len,eq⟩ := recurs
    have earlier : Recurs (forcing g x) r (a+t) :=
      ⟨q,c,nz,len,fun i hi => eq i (by omega)⟩
    exact (bit_bound g x _ _ _ width earlier).resolve_left (by unfold a; omega)
  apply Classical.byContradiction
  intro no
  have unique : ((List.range (H+1)).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j _ _ ne eq
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact no ⟨a+i,a+j,by omega,eq⟩
    · exact no ⟨a+j,a+i,by omega,eq.symm⟩
  have inside : (List.range (H+1)).map f ⊆ List.range H := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr (cap i (List.mem_range.mp hi))
  have := size_of_subset _ _ unique inside
  simp only [List.length_map, List.length_range] at this
  omega

theorem bounded_iff_repeat (g : Bool) (x : Nat) :
    Bounded (forcing g x) ↔ Repeats g x := by
  constructor
  · rintro ⟨r,h⟩
    exact long_prefix g x x r _ Nat.lt_two_pow_self (h _) (Nat.le_refl _)
  · rintro ⟨i,j,lt,eq⟩
    exact ⟨j, repeat_order g x i j lt eq⟩

theorem bounded_sublinear (b : Nat → Nat) (h : Bounded b) : Sublinear b := by
  obtain ⟨r,all⟩ := h
  exact fun D => ⟨D*r, fun n hn => ⟨r,hn,all n⟩⟩

theorem half_iff_repeat (g : Bool) (x : Nat) :
    Half (forcing g x) ↔ Repeats g x := by
  constructor
  · rintro ⟨N,half⟩
    obtain ⟨r,_,all⟩ := freeze _ N half
    exact (bounded_iff_repeat g x).mp ⟨r,all⟩
  · intro h
    exact bounded_sublinear _ ((bounded_iff_repeat g x).mpr h) 2

/-- For either machine, full sublinearity rules out every divergent
orbit, including arbitrarily slow divergence. It permits other cycles. -/
theorem sublinear_iff_repeat (g : Bool) (x : Nat) :
    Sublinear (forcing g x) ↔ Repeats g x :=
  ⟨fun h => (half_iff_repeat g x).mp (h 2),
    fun h => bounded_sublinear _ ((bounded_iff_repeat g x).mpr h)⟩

theorem universal (g : Bool) :
    (∀ x > 0, Sublinear (forcing g x)) ↔ (∀ x > 0, Repeats g x) :=
  ⟨fun h x hp => (sublinear_iff_repeat g x).mp (h x hp),
   fun h x hp => (sublinear_iff_repeat g x).mpr (h x hp)⟩

/-- Even one sufficiently low order per multiplicative band suffices.
Any subsequence with order/length tending to zero on a nonrepeating
orbit must have unbounded ratios between successive horizons. -/
theorem dense_iff_repeat (g : Bool) (x D : Nat) (pos : 0 < D) :
    (∃ N, ∀ n ≥ N, ∃ m, n ≤ m ∧ m ≤ D*n ∧
      ∃ r, D*(2*r) ≤ m ∧ Recurs (forcing g x) r m) ↔ Repeats g x := by
  constructor
  · rintro ⟨N,h⟩
    apply (half_iff_repeat _ _).mp
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨m,lo,hi,r,low,cert⟩ := h n hn
    exact ⟨r,Nat.le_of_mul_le_mul_left (Nat.le_trans low hi) pos,
      restrict _ _ _ _ cert lo⟩
  · intro rep
    obtain ⟨r,all⟩ := (bounded_iff_repeat _ _).mpr rep
    exact ⟨D*(2*r),fun n hn => ⟨n,Nat.le_refl _,Nat.le_mul_of_pos_left n pos,r,hn,all n⟩⟩

/-- Infinitely many strict crossings of half length on any orbit
without a repeated state. -/
theorem above_half (g : Bool) (x : Nat) (nr : ¬ Repeats g x) (N : Nat) :
    ∃ n ≥ N, ∀ r, Recurs (forcing g x) r n → n < 2*r := by
  apply Classical.byContradiction
  intro no
  apply nr
  apply (half_iff_repeat _ _).mp
  refine ⟨N, fun n hn => ?_⟩
  apply Classical.byContradiction
  intro none
  exact no ⟨n,hn,fun r hr => Nat.lt_of_not_ge (fun le => none ⟨r,le,hr⟩)⟩

/-- An order-r certificate eventually fails on a nonrepeating orbit.
At the first such failure length m, every new order s obeys m ≤ r+s. -/
theorem rebound (g : Bool) (x n r : Nat) (nr : ¬ Repeats g x)
    (low : Recurs (forcing g x) r n) :
    ∃ m > n, ∀ s, Recurs (forcing g x) s m → m ≤ r+s := by
  apply Classical.byContradiction
  intro no
  have keep (t : Nat) : Recurs (forcing g x) r (n+t) := by
    induction t with
    | zero => exact low
    | succ t ih =>
      apply Classical.byContradiction
      intro fails
      exact no ⟨n+t+1, by omega, fun s hs => jump _ _ _ _ ih fails hs⟩
  exact nr (long_prefix g x x r _ Nat.lt_two_pow_self
    (keep (16*r+3+x+2^(18*r+5))) (Nat.le_add_left _ _))

/-- If liminf order/length is zero on a nonrepeating orbit, then its
limsup is one. There must be spikes arbitrarily close to full length. -/
theorem extreme_orders (g : Bool) (x : Nat) (nr : ¬ Repeats g x)
    (cheap : CheapPrefixes (forcing g x)) (D N : Nat) :
    ∃ m > N, ∀ s, Recurs (forcing g x) s m → D*m < D*s + m := by
  obtain ⟨n,hn,r,small,h⟩ := cheap D N
  obtain ⟨m,hm,high⟩ := rebound _ _ _ _ nr h
  refine ⟨m,by omega,fun s hs => ?_⟩
  have mul := Nat.mul_le_mul_left D (high s hs)
  rw [Nat.mul_add] at mul
  omega

/-- The weaker subsequence version has a qualitatively different meaning.
For a nonrepeating orbit it is equivalent to arbitrarily late orders
arbitrarily close to the full prefix length. -/
theorem cheap_iff_extreme (g : Bool) (x : Nat) (nr : ¬ Repeats g x) :
    CheapPrefixes (forcing g x) ↔
      ∀ D N : Nat, ∃ m > N, ∀ s, Recurs (forcing g x) s m → D*m < D*s + m :=
  ⟨extreme_orders g x nr, cheap_of_extreme _⟩

end CollatzOrderDichotomy
