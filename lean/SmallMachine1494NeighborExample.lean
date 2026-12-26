import SmallMachine1494StreamExample

/-!
# Two radius-one replacements excluded by the repeated-block bound

These examples survive the finite reset and boundary screens. The output
for the initial context #11 is 11. Each complete interior neighborhood
emits a nonempty word. The last input letter has no known right neighbor,
so no block is emitted for it. From round two onward each example appends
a fixed block per round. The kernel verifies both finite obstructions.
-/

namespace SmallMachine1494NeighborExample
open SmallMachineSlow SmallMachine1494Top
open SmallMachine1494Productive SmallMachine1494Stream SmallMachine1494Branch
open SmallMachine1494RecordBlocks SmallMachine1494StreamExample

abbrev Rule := Nat → Nat → Nat → List Nat

/-- a and b are the two letters immediately preceding the remaining input. -/
def emit (h : Rule) (a b : Nat) : List Nat → List Nat
  | [] => []
  | c :: t => h a b c ++ emit h b c t

/-- Both examples always start with 11. Other initial contexts are unused. -/
def step (h : Rule) : List Nat → List Nat
  | a :: b :: t => [1,1] ++ emit h a b t
  | _ => []

def rounds (h : Rule) (seed : List Nat) : Nat → List Nat
  | 0 => seed
  | n+1 => step h (rounds h seed n)

private theorem emit_append (h : Rule) (a b x y : Nat) (s t : List Nat) :
    emit h a b (s ++ [x,y] ++ t) = emit h a b (s ++ [x,y]) ++ emit h x y t := by
  induction s generalizing a b with
  | nil => simp [emit,List.append_assoc]
  | cons u s ih =>
    simp only [List.cons_append,emit]
    rw [ih,List.append_assoc]

private theorem step_append (h : Rule) (x y : Nat) (s t : List Nat) :
    step h (s ++ [x,y] ++ t) = step h (s ++ [x,y]) ++ emit h x y t := by
  cases s with
  | nil => rfl
  | cons a s =>
    cases s with
    | nil => simp [step,emit]
    | cons b s =>
      simp only [List.cons_append,step]
      rw [emit_append]
      rfl

/-- A stable suffix and one expansion check suffice to compute every later round. -/
private theorem growth (h : Rule) (seed tail : List Nat) (x y : Nat)
    (last : ∃ s, rounds h seed 2 = s ++ [x,y])
    (ends : ∃ t, tail = t ++ [x,y])
    (first : rounds h seed 3 = rounds h seed 2 ++ tail)
    (closed : emit h x y tail = tail) (n : Nat) :
    rounds h seed (n+2+1) = rounds h seed (n+2) ++ tail := by
  suffices (∃ s, rounds h seed (n+2) = s ++ [x,y]) ∧
      rounds h seed (n+2+1) = rounds h seed (n+2) ++ tail from this.2
  induction n with
  | zero => exact ⟨last,first⟩
  | succ n ih =>
    obtain ⟨⟨s,hs⟩,e⟩ := ih
    obtain ⟨t,ht⟩ := ends
    constructor
    · exact ⟨rounds h seed (n+2) ++ t,by rw [e,ht,List.append_assoc]⟩
    · change step h (rounds h seed (n+2+1)) = step h (rounds h seed (n+2)) ++ tail
      rw [e,hs,step_append,closed]

/-- Contexts 011 and 111 have long images, all others copy the right bit. -/
def bare : Rule
  | 0, 1, 1 => [1,1,1,1]
  | 1, 1, 1 => [0,0,1,0]
  | _, _, c => [c]

def bareSeed := [1,1,0,1,0,0,1,0,1,0,0,0,1,0,1,0,1,0,0,1,0,0,0,1,1]
def bareTail := [0,0,1,0,0,0,1,0,0,0,1,0]

theorem bare_growth (n : Nat) :
    rounds bare bareSeed (n+2+1) = rounds bare bareSeed (n+2) ++ bareTail := by
  apply growth _ _ _ 1 0
  · exact ⟨(rounds bare bareSeed 2).take 38,by decide +kernel⟩
  · exact ⟨bareTail.take 10,by decide +kernel⟩
  · decide +kernel
  · decide +kernel

/-- Only the context 000 differs from copying the right bit. -/
def headed : Rule
  | 0, 0, 0 => [0,0,1]
  | _, _, c => [c]

def headedSeed := [1,1,1,0,1,0,0,1,0,1,1,1,1,0,1,0,0,1,1,1,0,1,0,0,0]
def headedTail := [0,0,1,1]

theorem headed_growth (n : Nat) :
    rounds headed headedSeed (n+2+1) = rounds headed headedSeed (n+2) ++ headedTail := by
  apply growth _ _ _ 1 1
  · exact ⟨(rounds headed headedSeed 2).take 29,by decide +kernel⟩
  · exact ⟨[0,0],by decide +kernel⟩
  · decide +kernel
  · decide +kernel

/-- The two finite seeds give nested prefixes from the start. -/
theorem initial :
    (rounds bare bareSeed 1).take 25 = bareSeed ∧
    (rounds bare bareSeed 2).take 28 = rounds bare bareSeed 1 ∧
    (rounds headed headedSeed 1).take 25 = headedSeed ∧
    (rounds headed headedSeed 2).take 27 = rounds headed headedSeed 1 := by
  decide +kernel

private def appendCopies (base tail : List Nat) : Nat → List Nat
  | 0 => base
  | n+1 => appendCopies base tail n ++ tail

private theorem fast (h : Rule) (seed tail : List Nat)
    (g : ∀ n, rounds h seed (n+2+1) = rounds h seed (n+2) ++ tail)
    (n : Nat) : rounds h seed (n+2) = appendCopies (rounds h seed 2) tail n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change rounds h seed (n+2+1) = _
    rw [g n,appendCopies,ih]

def bareCandidate := (rounds bare bareSeed 42).take 520
def headedCandidate := ((rounds headed headedSeed 115).drop 1).take 481

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem bare_repeat : Copies 12 546 41 (pack bareCandidate) := by
  unfold bareCandidate
  rw [show 42 = 40+2 by decide,fast _ _ _ bare_growth 40]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem headed_repeat : Copies 12 2457 38 (pack headedCandidate) := by
  unfold headedCandidate
  rw [show 115 = 113+2 by decide,fast _ _ _ headed_growth 113]
  decide +kernel

private theorem exclude {w : Nat → Word} (h : Chain w) (n k d b : Nat)
    (nz : b ≠ 0) (size : n+2 = k*12+d) (bad : d+12 ≤ k)
    {v : List Nat} (rep : Copies 12 b k (pack v)) : trace w n ≠ v := by
  intro e
  have block : Blocks (value (w n)) 0 12 k := by
    refine ⟨b,nz,?_⟩
    rw [Nat.pow_zero,Nat.div_one,← trace_value h,e]
    exact rep
  have node := h.nodes n
  have ht : width (value (w n)) = k*12+d := by
    change SmallMachine1494RecordTree.height (w n) = _
    rw [node.2.1,show (w n).length = n+1 from h.size 0 n]
    exact size
  exact Nat.not_lt.mpr bad (node_blocks node block (by decide) (by decide) ht)

theorem bare_excluded {w : Nat → Word} (h : Chain w) : trace w 519 ≠ bareCandidate :=
  exclude h 519 41 29 546 (by decide) (by decide) (by decide) bare_repeat

theorem headed_excluded {w : Nat → Word} (h : Chain w) : trace w 480 ≠ headedCandidate :=
  exclude h 480 38 26 2457 (by decide) (by decide) (by decide) headed_repeat

end SmallMachine1494NeighborExample
