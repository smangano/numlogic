import SmallMachineRankStep
import SmallMachineRankCompare

/-!
# Every step of U from a positive word other than 1 decreases the rank

Read one column at a time. The node combines the comparison state with
the pending input bit, carry and nontriviality flag of RankStep. Checking
closure under both possible next bits turns the finite calculation into
a proof for arbitrary widths. The kernel checks the closed set itself,
so correctness does not depend on the search finding a least fixed point.
-/

namespace SmallMachineRank
open SmallMachineU

namespace Compare

private structure Node where
  state : State
  pending : Bool
  carry : Carry
  seen : Bool
  deriving DecidableEq, Repr

private def even : Node := ⟨start,false,none,false⟩
private def odd : Node := ⟨start,true,some 2,false⟩

private def move (v : Node) (b : Bool) : Node :=
  ⟨step v.state v.pending (outBit v.carry b), b, nextCarry v.carry b, v.seen || b⟩

private def done (v : Node) : Bool :=
  if v.seen && !v.pending && (v.carry == none || v.carry == some 0)
  then result (step v.state false false) else true

private def mem (v : Node) (xs : List Node) : Bool :=
  xs.any (fun w => decide (v = w))

private def search : Nat → List Node → List Node → List Node
  | 0, _, seen => seen
  | _, [], seen => seen
  | n+1, v::rest, seen =>
    if mem v seen then search n rest seen
    else search n (move v false :: move v true :: rest) (v::seen)

private def nodes := search 800 [even,odd] []

private def check (v : Node) : Bool :=
  (mem (move v false) nodes && mem (move v true) nodes) && done v

-- Search fuel only affects whether the kernel accepts this certificate.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem checked : ((mem even nodes && mem odd nodes) && nodes.all check) = true := by
  decide +kernel

private theorem member {v : Node} : mem v nodes = true ↔ v ∈ nodes := by
  simp [mem,List.any_eq_true]

private theorem certify :
    (even ∈ nodes ∧ odd ∈ nodes) ∧ nodes.all check = true := by
  simpa only [Bool.and_eq_true,member] using checked

private theorem inductive_set {v : Node} (h : v ∈ nodes) :
    (move v false ∈ nodes ∧ move v true ∈ nodes) ∧ done v = true := by
  have ok := List.all_eq_true.mp certify.2 v h
  rwa [check,Bool.and_eq_true,Bool.and_eq_true,member,member] at ok

theorem drops : Drops U order := by
  let P := fun s p c a => (⟨s,p,c,a⟩ : Node) ∈ nodes
  have closed (s p c a b) (h : P s p c a) :
      P (step s p (outBit c b)) b (nextCarry c b) (a || b) := by
    have good := (inductive_set h).1
    cases b
    · exact good.1
    · exact good.2
  have finish0 (s) (h : P s false none true) : accepts s :=
    (inductive_set h).2
  have finish1 (s) (h : P s false (some 0) true) : accepts s :=
    (inductive_set h).2
  intro x hx
  obtain ⟨n,hn,acc⟩ := step_check step start accepts P certify.1.1 certify.1.2
    closed finish0 finish1 x hx
  have pos : 0 < x := by omega
  exact (compares pos (positive pos) (Nat.le_trans (Nat.le_max_left _ _) hn)
    (Nat.le_trans (Nat.le_max_right _ _) hn)).mp acc

end Compare

theorem u_ranking : Ranking U Compare.order :=
  ⟨Compare.regular,Compare.blocks.trans,Compare.drops,Compare.blocks.wf⟩

/-- A separate convergence proof using only the rank and positivity. -/
theorem u_from_rank {x : Nat} (hx : 0 < x) : Converges x := by
  induction x using u_ranking.2.2.2.induction with
  | h x ih =>
    by_cases one : x = 1
    · exact ⟨0,one⟩
    have next := positive hx
    have smaller : Edge Compare.order (U x) x :=
      ⟨hx,next,u_ranking.2.2.1 x (by omega)⟩
    obtain ⟨t,hit⟩ := ih _ smaller next
    refine ⟨1+t,?_⟩
    rw [orbit_add]
    exact hit

end SmallMachineRank
