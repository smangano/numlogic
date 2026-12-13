import CollatzMersenneReentry

/-!
# What a density-one subsequence in the exact-nine class would prove

Counts use integers strictly below a cutoff. The bad-seed predicate excludes
zero and `below` uses classical membership for eventual convergence.
All lower-density and subsequence assertions are integer inequalities.
-/

namespace CollatzReentryDensity

open CollatzDescent CollatzCoalescence CollatzMersenneReentry

/-- The size multiplier in the bounded inverse construction. -/
def scale : Nat := 2^13123

/-- Nonconverging positive integers. -/
def Bad (n : Nat) : Prop := 0 < n ∧ ¬ ReachesCycle n

def Row (n : Nat) : Prop := n % 1024 = 511

noncomputable def below (P : Nat → Prop) (X : Nat) : List Nat := by
  classical
  exact (List.range X).filter (fun n => decide (P n))

noncomputable def count (P : Nat → Prop) (X : Nat) : Nat := (below P X).length

private theorem mem_below (P : Nat → Prop) (X n : Nat) :
    n ∈ below P X ↔ n < X ∧ P n := by
  classical
  simp [below]

private theorem distinct_below (P : Nat → Prop) (X : Nat) : (below P X).Nodup := by
  classical
  exact (List.nodup_range.filter _)

private theorem count_mono (P : Nat → Prop) {X Y : Nat} (le : X ≤ Y) :
    count P X ≤ count P Y := by
  classical
  exact ((List.range_sublist.mpr le).filter _).length_le

private theorem count_le_cutoff (P : Nat → Prop) (X : Nat) : count P X ≤ X := by
  classical
  simpa [count, below] using List.length_filter_le (fun n => decide (P n)) (List.range X)

private theorem length_le_of_cover (xs ys : List Nat)
    (distinct : xs.Nodup) (cover : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    have member := cover List.mem_cons_self
    have rest : xs ⊆ ys.erase a := by
      intro b hb
      have ne : b ≠ a := fun eq => fresh (eq ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (cover (List.mem_cons_of_mem _ hb))
    have le := ih (ys.erase a) tail rest
    rw [List.length_erase_of_mem member] at le
    have pos := List.length_pos_of_mem member
    simp only [List.length_cons]
    omega

/-- Separate the seeds with many factors of two from the seeds with
one of finitely many possible binary valuations. -/
private theorem split_height (H n : Nat) :
    2^H ∣ n ∨ ∃ h < H, ∃ u, u%2=1 ∧ n=2^h*u := by
  induction H generalizing n with
  | zero => simp
  | succ H ih =>
    by_cases even : n%2=0
    · have form : n=2*(n/2) := by omega
      rcases ih (n/2) with ⟨q,eq⟩ | ⟨h,small,u,odd,eq⟩
      · left
        exact ⟨q, by rw [Nat.pow_succ']; calc
                       n = 2*(n/2) := form
                       _ = _ := by rw [eq]; ac_rfl⟩
      · right
        exact ⟨h+1,by omega,u,odd,by rw [Nat.pow_succ']; calc
                                      n = 2*(n/2) := form
                                      _ = _ := by rw [eq]; ac_rfl⟩
    · exact Or.inr ⟨0,by omega,n,by omega,by simp⟩

private def recover (a h t : Nat) : Nat :=
  2^h*((2*(iterate a 9 / 2^t)-1)/3)

private theorem uniform_flatMap {α β : Type}
    (xs : List α) (f : α → List β) (k : Nat) (size : ∀ x, (f x).length = k) :
    (xs.flatMap f).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, size, ih, Nat.succ_mul, Nat.add_comm]

/-- Unconditional finite counting inequality. Multiples of 2^H cost at
most L slots. For every other nonconverging seed the pair of bounded
indices and its exact-nine ancestor reconstruct that seed. -/
theorem finite_transport (H L : Nat) :
    count Bad (2^H*L) ≤ L + (H*13122)*count (fun a => Row a ∧ Bad a) (scale*(2^H*L)) := by
  let X := 2^H*L
  let sources := below Bad X
  let row := below (fun a => Row a ∧ Bad a) (scale*X)
  let multiples := (List.range L).map (2^H * ·)
  let candidates (a : Nat) := (List.range H).flatMap fun h =>
    (List.range 13122).map fun j => recover a h (j+1)
  have size (a : Nat) : (candidates a).length = H*13122 := by
    change ((List.range H).flatMap _).length = _
    rw [uniform_flatMap _ _ 13122 (by intro h; simp), List.length_range]
  have cover : sources ⊆ multiples ++ row.flatMap candidates := by
    intro n member
    obtain ⟨low,pos,bad⟩ := (mem_below Bad X n).mp member
    rcases split_height H n with ⟨m,form⟩ | ⟨h,small,u,odd,form⟩
    · apply List.mem_append_left
      apply List.mem_map.mpr
      exact ⟨m, List.mem_range.mpr (Nat.lt_of_mul_lt_mul_left (form ▸ low)), form.symm⟩
    · obtain ⟨a,t,cls,tpos,tbound,abad,asize,_,rebuild⟩ :=
        bad_seed_transport n h u form odd bad
      have apositive : 0<a := by omega
      change a < scale*(n+1) at asize
      have fits : a < scale*X := Nat.lt_of_lt_of_le asize (Nat.mul_le_mul_left scale low)
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨a, (mem_below _ _ _).mpr ⟨fits,cls,apositive,abad⟩, ?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨h,List.mem_range.mpr small,List.mem_map.mpr ⟨t-1,List.mem_range.mpr (by omega),?_⟩⟩
      rw [show t-1+1=t by omega]
      exact rebuild.symm
  have bound := length_le_of_cover sources _ (distinct_below _ _) cover
  rw [List.length_append, uniform_flatMap _ _ _ size] at bound
  simpa only [sources, multiples, List.length_map, List.length_range, row, count,
    X, Nat.mul_comm (H*13122)] using bound

/-- Integer form of positive lower density for a set. -/
def PositiveLower (P : Nat → Prop) : Prop :=
  ∃ D > 0, ∃ N, ∀ X ≥ N, X ≤ D * count P X

/-- A counterexample has a basin of positive lower density. This is
the external input. Mazur's fixed-target predecessor theorem implies
it by choosing a target coprime to three on a nonconverging orbit. -/
def CounterexampleDensity : Prop :=
  (∃ n, Bad n) → PositiveLower Bad

/-- Arbitrarily large cutoffs at which the failing fraction in the
specified row is less than 1/Q. The denominator is the *actual*
number of row members below the cutoff. -/
def DensityOneSubsequence : Prop :=
  ∀ Q lower : Nat, ∃ X ≥ lower, Q * count (fun a => Row a ∧ Bad a) X < count Row X

/-- No external density assumption is used for the transfer from the
full population to the exact-nine row. -/
theorem lower_density_transport (many : PositiveLower Bad) :
    PositiveLower (fun a => Row a ∧ Bad a) := by
  obtain ⟨D,dpos,N,global⟩ := many
  let H := 2*D
  let R := 2^H
  let M := H*13122
  let A := scale*R
  have slope : 2*D ≤ R := Nat.le_of_lt Nat.lt_two_pow_self
  have rpos : 0 < R := Nat.two_pow_pos _
  have spos : 0 < scale := by unfold scale; apply Nat.two_pow_pos
  have apos : 0 < A := Nat.mul_pos spos rpos
  have mpos : 0 < M := Nat.mul_pos (by dsimp [H]; omega) (by decide)
  have grid (L : Nat) (large : N ≤ L) :
      L ≤ M * count (fun a => Row a ∧ Bad a) (A*L) := by
    have g := global (R*L) (Nat.le_trans large (Nat.le_mul_of_pos_left _ rpos))
    have cover := finite_transport H L
    change count Bad (R*L) ≤ L+M*count (fun a => Row a ∧ Bad a) (scale*(R*L)) at cover
    rw [← Nat.mul_assoc] at cover
    have lo := Nat.mul_le_mul_right L slope
    rw [Nat.mul_assoc] at lo
    have hi := Nat.le_trans (Nat.le_trans lo g) (Nat.mul_le_mul_left D cover)
    change 2*(D*L) ≤ D*(L+M*count (fun a => Row a ∧ Bad a) (A*L)) at hi
    rw [Nat.mul_add] at hi
    exact Nat.le_of_mul_le_mul_left (by omega : D*L ≤ D*(M*count (fun a => Row a ∧ Bad a) (A*L))) dpos
  refine ⟨(2*A)*M, Nat.mul_pos (Nat.mul_pos (by decide) apos) mpos, A*(N+1), ?_⟩
  intro Y large
  let L := Y/A
  have lbig : N+1 ≤ L := (Nat.le_div_iff_mul_le apos).mpr (by simpa [Nat.mul_comm] using large)
  have bound := grid L (by omega)
  have fits : A*L ≤ Y := Nat.mul_div_le Y _
  have cnt := count_mono (fun a => Row a ∧ Bad a) fits
  have upto : L ≤ M*count (fun a => Row a ∧ Bad a) Y :=
    Nat.le_trans bound (Nat.mul_le_mul_left M cnt)
  have edge : Y < A*(L+1) := Nat.lt_mul_div_succ _ apos
  calc
    Y ≤ A*(L+1) := Nat.le_of_lt edge
    _ ≤ A*(2*L) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ A*(2*(M*count (fun a => Row a ∧ Bad a) Y)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 upto)
    _ = (2*A)*M*count (fun a => Row a ∧ Bad a) Y := by ac_rfl

private theorem row_count_lower (X : Nat) : X/1024 ≤ count Row X := by
  let representatives := (List.range (X/1024)).map (fun j => 1024*j+511)
  have distinct : representatives.Nodup := by
    dsimp only [representatives,List.Nodup]
    rw [List.pairwise_map]
    exact (List.nodup_range (n := X/1024)).imp (by intro a b different same; omega)
  have cover : representatives ⊆ below Row X := by
    intro n member
    obtain ⟨j,inRange,rfl⟩ := List.mem_map.mp member
    have small := List.mem_range.mp inRange
    have next := Nat.mul_le_mul_left 1024 (show j+1 ≤ X/1024 by omega)
    have grid := Nat.mul_div_le X 1024
    apply (mem_below _ _ _).mpr
    exact ⟨by omega,by unfold Row; omega⟩
  simpa [representatives,count] using length_le_of_cover representatives _ distinct cover

/-- Having a subsequence with vanishing failure fraction in the row is
equivalent, *without* a density theorem, to the global bad set having
lower density zero. Thus passing to this class cannot hide a dense
population of nonconverging starts. -/
theorem criterion_iff_no_positive_lower :
    DensityOneSubsequence ↔ ¬ PositiveLower Bad := by
  constructor
  · intro sub many
    obtain ⟨D,_,N,lower⟩ := lower_density_transport many
    obtain ⟨X,large,low⟩ := sub D N
    have bound := lower X large
    have total := count_le_cutoff Row X
    omega
  · intro noDensity Q N
    apply Classical.byContradiction
    intro noCutoff
    let d := 2048*(Q+1)
    apply noDensity
    refine ⟨d,by dsimp [d]; omega,max N 1024,?_⟩
    intro X big
    have nbig := Nat.le_trans (Nat.le_max_left N 1024) big
    have xbig := Nat.le_trans (Nat.le_max_right N 1024) big
    have rowBound : count Row X ≤ Q*count (fun a => Row a ∧ Bad a) X := by
      apply Nat.le_of_not_gt
      exact fun less => noCutoff ⟨X,nbig,less⟩
    have countBad : count (fun a => Row a ∧ Bad a) X ≤ count Bad X := by
      apply length_le_of_cover _ _ (distinct_below _ _)
      intro a member
      obtain ⟨small,_,bad⟩ := (mem_below _ _ _).mp member
      exact (mem_below _ _ _).mpr ⟨small,bad⟩
    have ratio := Nat.le_trans (row_count_lower X) (Nat.le_trans rowBound
      (Nat.mul_le_mul_left Q countBad))
    calc
      X ≤ 2048*(X/1024) := by omega
      _ ≤ 2048*(Q*count Bad X) := Nat.mul_le_mul_left 2048 ratio
      _ ≤ d*count Bad X := by
        dsimp [d]
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ Q))

/-- Existence of a density-one subsequence in the exact-nine row is
equivalent to all positive orbits reaching the trivial cycle, assuming
only the stated counterexample density input. -/
theorem criterion_iff_collatz (density : CounterexampleDensity) :
    DensityOneSubsequence ↔ ∀ n : Nat, 0<n → ReachesCycle n := by
  constructor
  · intro sub n pos
    apply Classical.byContradiction
    intro bad
    exact criterion_iff_no_positive_lower.mp sub (density ⟨n,pos,bad⟩)
  · intro all Q N
    let X := N+512
    refine ⟨X,by dsimp [X]; omega,?_⟩
    have empty : below (fun a => Row a ∧ Bad a) X = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a member
      obtain ⟨_,_,pos,bad⟩ := (mem_below _ _ _).mp member
      exact bad (all a pos)
    have yes : 511 ∈ below Row X :=
      (mem_below _ _ _).mpr ⟨by dsimp [X]; omega,by unfold Row; decide⟩
    simpa [count,empty] using List.length_pos_of_mem yes

/-- Ordinary unaccelerated Collatz clock used by the external theorem. -/
def ordinaryStep (n : Nat) : Nat := if n%2=0 then n/2 else 3*n+1

def ordinaryIterate (n : Nat) : Nat → Nat
  | 0 => n
  | t+1 => ordinaryStep (ordinaryIterate n t)

/-- The external fixed-target input, written with an integer reciprocal
density constant. Each positive target prime to three may have its own
constant and threshold. -/
def FixedTargetPredecessorDensity : Prop :=
  ∀ y : Nat, 0 < y → y%3 ≠ 0 →
    PositiveLower (fun n => 0<n ∧ ∃ t, ordinaryIterate n t = y)

private theorem ordinary_preserves (x : Nat) (good : ReachesCycle x) :
    ReachesCycle (ordinaryStep x) := by
  by_cases even : x%2=0
  · apply reaches_cycle_of_merge (ordinaryStep x) x 0 1 _ good
    simp [ordinaryStep,iterate,step,even]
  · apply reaches_cycle_of_merge (ordinaryStep x) x 1 1 _ good
    simp [ordinaryStep,iterate,step,even,show (3*x+1)%2=0 by omega]

private theorem good_target_of_good_start (n t : Nat) (good : ReachesCycle n) :
    ReachesCycle (ordinaryIterate n t) := by
  induction t with
  | zero => exact good
  | succ t ih => exact ordinary_preserves _ ih

/-- The ordinary predecessor theorem implies the global density
consequence used above, including the change of Collatz clocks. -/
theorem density_from_fixed_targets (external : FixedTargetPredecessorDensity) :
    CounterexampleDensity := by
  rintro ⟨n,pos,bad⟩
  rcases split_height (n+1) n with divides | ⟨h,_,u,odd,split⟩
  · have tooBig := Nat.le_of_dvd pos divides
    have lower : n+1 < 2^(n+1) := Nat.lt_two_pow_self
    omega
  · let y := step u
    have value : y=(3*u+1)/2 := by simp [y,step,show u%2≠0 by omega]
    have unit : y%3≠0 := by rw [value]; omega
    have ypos : 0<y := by rw [value]; omega
    have hits : iterate n (h+1)=y := by
      rw [split,CollatzRunDescent.iterate_add_steps, CollatzRunDescent.iterate_two_pow_mul]
      rfl
    have ybad : ¬ReachesCycle y := fun g => bad (reaches_cycle_of_merge n y (h+1) 0 hits g)
    obtain ⟨D,dpos,N,lower⟩ := external y ypos unit
    refine ⟨D,dpos,N,fun X large => Nat.le_trans (lower X large) (Nat.mul_le_mul_left D ?_)⟩
    apply length_le_of_cover _ _ (distinct_below _ _)
    intro z member
    obtain ⟨small,zpos,t,meet⟩ := (mem_below _ _ _).mp member
    apply (mem_below _ _ _).mpr
    refine ⟨small,zpos,fun zg => ybad ?_⟩
    rw [←meet]
    exact good_target_of_good_start z t zg

theorem criterion_from_fixed_targets (external : FixedTargetPredecessorDensity) :
    DensityOneSubsequence ↔ ∀ n : Nat, 0<n → ReachesCycle n :=
  criterion_iff_collatz (density_from_fixed_targets external)

end CollatzReentryDensity
