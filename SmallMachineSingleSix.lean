import SmallMachineSingle

/-!
# One extra slot is sometimes necessary

At width six and start six, cap one confines all walks to a three-cycle.
Cap two suffices even for a path all the way to residue zero. A separate
example at width 44 witnesses three successive levels of branching.
-/
namespace SmallMachineSingleSix
open SmallMachineSingle SmallMachineThin SmallMachineSpacing SmallMachinePairCarry

variable {x y a : Nat}

def cycle : List Nat := [6,53,24]

def stays (x a : Nat) : Bool :=
  decide ((a≠0 ∨ delta (2^6) x=false) →
    size 6 (pair (2^6) x a)≤1 → pair (2^6) x a ∈ cycle)

theorem audit :
    pair (2^6) 6 1=53 ∧ pair (2^6) 53 1=24 ∧ pair (2^6) 24 0=6 ∧
    delta (2^6) 24=false ∧
    cycle.all (fun z => decide (z<2^6 ∧ size 6 z=1) && stays z 0 && stays z 1)=true := by
  decide +kernel

theorem invariant (h : x∈cycle) :
    size 6 x=1 ∧ ∀ a, a<2 → (a≠0 ∨ delta (2^6) x=false) →
      size 6 (pair (2^6) x a)≤1 → pair (2^6) x a∈cycle := by
  have t := List.all_eq_true.mp audit.2.2.2.2 x h
  simp only [Bool.and_eq_true,stays,decide_eq_true_eq] at t
  refine ⟨t.1.1.2,fun a b => ?_⟩
  rcases show a=0 ∨ a=1 by omega with rfl|rfl
  · exact t.1.2
  · exact t.2

theorem confined (p : Capped 6 1 x y) (h : x∈cycle) : y∈cycle := by
  induction p with
  | stop => exact h
  | step _ _ b g t ih =>
    apply ih
    apply (invariant h).2 _ b g
    cases t <;> assumption

theorem trapped (h : x∈cycle) : ¬ Emptyable 6 1 x := by
  rintro ⟨y,p,e⟩
  have := (invariant (confined p h)).1
  omega

private theorem link (b : a<2) (g : a≠0 ∨ delta (2^6) x=false)
    (lt : x<2^6) (cost : size 6 x≤2) (eq : pair (2^6) x a=y)
    (tail : Capped 6 2 y 0) : Capped 6 2 x 0 :=
  .step lt cost b g (eq.symm ▸ tail)

/-- The path 6 → 5 → 20 → 21 → 0 uses exactly one extra slot at 5. -/
theorem escape : Capped 6 2 6 0 := by
  apply link (a:=0) (y:=5) <;> try decide +kernel
  apply link (a:=1) (y:=20) <;> try decide +kernel
  apply link (a:=1) (y:=21) <;> try decide +kernel
  apply link (a:=1) (y:=0) <;> try decide +kernel
  exact .stop (by decide) (by decide +kernel)

theorem sharp (c : Nat) : Emptyable 6 c 6 ↔ 2≤c := by
  constructor
  · rintro ⟨y,p,e⟩
    apply Nat.le_of_not_lt
    intro h
    exact trapped (by decide : 6∈cycle) ⟨y,p.raise (by omega),e⟩
  · exact fun h => ⟨0,escape.raise h,by decide +kernel⟩

theorem home (c : Nat) : Capped 6 c 6 0 ↔ 2≤c :=
  ⟨fun p => (sharp c).mp ⟨0,p,by decide +kernel⟩,escape.raise⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem depth_three :
    candidate 44 1053176558862 ∧
    tree 44 3 1053176558862=true ∧ tree 44 4 1053176558862=false := by
  unfold candidate
  decide +kernel

end SmallMachineSingleSix
