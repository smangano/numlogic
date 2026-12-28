import SmallMachine1494SymbolicComplete
import SmallMachine1494SymbolicMandatory
import SmallMachine1494SymbolicCuts

/-!
# A finite upper bound on all individually compulsory factors

A factor is compulsory at (H,d) if every genuine path from zero ending
at or above H and admitting d unrestricted lifts contains it. Eleven
paths suffice for the upper bound. Every factor shared by those paths
occurs in one of eight words. The opposite inclusion uses independent
closure tables, valid for paths of arbitrary duration.
-/

namespace SmallMachine1494Symbolic
open SmallMachineSlow SmallMachine1494Free SmallMachine1494Lift

def Compulsory (H d : Nat) (p : List Tag) : Prop :=
  ∀ w z, Path 0 w z → H ≤ z → LiftDepth d w → p <:+: w

private def occurs (p w : List Tag) : Bool :=
  (List.range (w.length+1)).any fun i => p.isPrefixOf (w.drop i)

private theorem occurrence {p w : List Tag} : occurs p w = true ↔ p <:+: w := by
  rw [occurs, List.any_eq_true]
  constructor
  · rintro ⟨i,_,hit⟩
    exact (List.isPrefixOf_iff_prefix.mp hit).isInfix.trans (List.drop_suffix i w).isInfix
  · rintro ⟨a,b,rfl⟩
    refine ⟨a.length, List.mem_range.mpr ?_, List.isPrefixOf_iff_prefix.mpr ?_⟩
    · simp only [List.length_append]; omega
    · rw [List.append_assoc, List.drop_left]
      exact ⟨b,rfl⟩

private def reaches : Nat → List Tag → Bool
  | x, [] => decide (4096 ≤ x)
  | x, t :: ts => low x == parity t && reaches (g (state (choice t)) x) ts

private theorem reached {w : List Tag} {x : Nat} (ok : reaches x w = true) :
    ∃ z, Path x w z ∧ 4096 ≤ z := by
  induction w generalizing x with
  | nil => exact ⟨x, rfl, of_decide_eq_true ok⟩
  | cons t ts ih =>
    rw [reaches, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨z,p,big⟩ := ih ok.2
    exact ⟨z, by rw [Path]; exact ⟨ok.1,p⟩, big⟩

-- The first word anchors the test. For each suffix of it, a hint n
-- gives a prefix covered by a top word. A longer prefix is either
-- impossible or absent from at least one of the remaining witnesses.
private def anchor : List Tag :=
  [1,2,3,3,2,3,2,1,0,2,0,2,3,0,3,0,2,1,2,0,0,2,3,3,0,0,2,1,0,0,0,2,2,2,0,0,2,1,2,2,0,2,2]

private def others : List (List Tag) :=
  [[1,2,3,3,2,3,2,1,0,2,0,2,3,0,3,0,2,1,2,0,0,3,0,0,2,3,3,0,0,2,1,0,0,0,2,2,2,0,0,3,3,3,0,0,2,2],
   [1,2,3,3,2,3,2,1,0,2,0,2,3,0,3,0,2,1,2,0,0,2,3,3,0,0,2,1,1,3,0,2,2,2,0,0,2,1,2,2,0,2,2],
   [1,2,3,3,2,3,2,1,0,2,0,2,3,0,2,3,0,3,0,2,1,2,0,0,2,3,3,0,0,2,1,0,0,0,2,2,2,0,0,2,1,2,2,0,2,2],
   [1,2,3,3,2,3,2,1,0,2,1,0,2,0,2,3,0,3,0,2,1,2,0,0,2,3,3,0,0,2,1,0,0,0,2,2,2,0,0,2,1,2,2,0,2,2],
   [1,2,3,3,2,3,2,1,0,2,0,2,3,0,3,0,2,0,0,2,1,3,2,1,2,0,0,2,3,3,0,0,2,1,0,0,0,2,2,2,0,0,2,1,3,0,0,2,2],
   [1,2,3,3,2,3,2,1,0,2,0,2,3,0,3,0,2,1,2,0,0,2,3,3,0,1,1,3,0,2,1,0,0,0,2,2,2,0,0,2,1,2,2,0,2,2],
   [1,2,3,3,2,3,2,1,0,2,0,2,3,0,3,0,2,1,2,0,0,2,3,3,0,0,2,1,0,0,0,2,3,0,0,0,2,1,3,0,0,2,3],
   [1,2,3,3,2,3,3,2,3,2,1,0,2,0,2,3,0,3,0,2,1,2,0,0,2,3,3,0,0,2,1,0,0,0,2,2,2,0,0,2,1,2,2,0,2,2],
   [1,2,3,3,2,3,2,1,0,2,0,2,3,0,3,0,2,1,2,0,0,3,0,0,2,2,0,2,3,3,0,0,2,1,0,0,0,2,2,2,0,0,2,1,2,2,0,2,2],
   [1,2,3,3,2,3,2,1,0,2,0,2,3,0,3,0,2,1,2,0,0,2,3,3,0,1,1,3,0,2,1,0,0,0,2,2,2,0,0,3,3,3,0,0,2,2]]

private def caps : List Nat :=
  [6,9,8,7,6,5,8,7,6,5,7,6,5,4,3,3,5,4,3,3,5,4,3,2,3,3,3,2,2,3,2,1,1,3,3,3,3,2,1,3,2,1,1,0]

/-- The first and eighth paths in the existing witness table, named
for their endpoints so the individual cut tests reuse the same data. -/
def word7464 : List Tag := anchor
def word7471 : List Tag := others[6]'(by decide +kernel)

private def valid (w : List Tag) : Bool := reaches 0 w && run6 0 w != 11

private theorem witnesses : (anchor :: others).all valid = true := by
  decide +kernel

private def covered (i : Nat) : Bool :=
  let s := anchor.drop i
  let n := caps[i]?.getD 0
  tops.any (occurs (s.take n)) &&
    (decide (s.length ≤ n) || others.any fun w => !occurs (s.take (n+1)) w)

set_option maxHeartbeats 4000000 in
private theorem checked : (List.range (anchor.length+1)).all covered = true := by
  decide +kernel

theorem reaching_example : ∃ w z, Path 0 w z ∧ 4096 ≤ z ∧ LiftDepth 6 w := by
  have ok := List.all_eq_true.mp witnesses anchor (List.mem_cons_self ..)
  simp only [valid, Bool.and_eq_true, bne_iff_ne] at ok
  obtain ⟨z,p,big⟩ := reached ok.1
  exact ⟨_,z,p,big,accepted_depth6 ok.2⟩

private theorem shorter {s : List Tag} {i j : Nat} (le : i ≤ j) :
    s.take i <:+: s.take j := by
  have h := List.take_prefix i (s.take j)
  rw [List.take_take, Nat.min_eq_left le] at h
  exact h.isInfix

theorem Compulsory.below_top {H d : Nat} {p : List Tag}
    (must : Compulsory H d p) (height : H ≤ 4096) (depth : d ≤ 6) :
    ∃ t ∈ tops, p <:+: t := by
  have all (w : List Tag) (mem : w ∈ anchor :: others) : p <:+: w := by
    have ok := List.all_eq_true.mp witnesses w mem
    simp only [valid, Bool.and_eq_true, bne_iff_ne] at ok
    obtain ⟨z,h,big⟩ := reached ok.1
    exact must w z h (Nat.le_trans height big) ((accepted_depth6 ok.2).of_le depth)
  obtain ⟨a,b,e⟩ := all anchor (List.mem_cons_self ..)
  have pos : a.length ∈ List.range (anchor.length + 1) := by
    apply List.mem_range.mpr
    rw [← e, List.length_append, List.length_append]
    omega
  have hit := List.all_eq_true.mp checked a.length pos
  let s := anchor.drop a.length
  let n := caps[a.length]?.getD 0
  change (tops.any (occurs (s.take n)) && (decide (s.length ≤ n) ||
    others.any fun w => !occurs (s.take (n+1)) w)) = true at hit
  rw [Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true] at hit
  obtain ⟨⟨t,mem,inside⟩,stop⟩ := hit
  have pre : p <+: s := by
    unfold s
    rw [← e, List.append_assoc, List.drop_left]
    exact ⟨b,rfl⟩
  have eq := List.prefix_iff_eq_take.mp pre
  have bound : p.length ≤ n := by
    rcases stop with endOfWord | missing
    · exact Nat.le_trans pre.length_le (of_decide_eq_true endOfWord)
    apply Nat.le_of_not_lt
    intro longer
    obtain ⟨w,m,absent⟩ := List.any_eq_true.mp missing
    have hit' := all w (List.mem_cons_of_mem _ m)
    have sub := shorter (s := s) (i := n+1) (j := p.length) longer
    have seen := occurrence.mpr (sub.trans (eq ▸ hit' : s.take p.length <:+: w))
    rw [seen] at absent
    contradiction
  refine ⟨t, mem, ?_⟩
  exact (show p <:+: s.take n from eq.symm ▸ shorter (s := s) bound).trans
    (occurrence.mp inside)

theorem compulsory_iff {H d : Nat} (h₁ : 256 ≤ H) (h₂ : H ≤ 4096)
    (d₁ : 4 ≤ d) (d₂ : d ≤ 6) (p : List Tag) :
    Compulsory H d p ↔ ∃ t ∈ tops, p <:+: t := by
  constructor
  · exact fun h => h.below_top h₂ d₂
  · rintro ⟨t,mem,sub⟩ w z path high lifts
    obtain ⟨x,y,rfl⟩ := mandatory_at_256 path (Nat.le_trans h₁ high)
      (depth4_accepted (lifts.of_le d₁)) t mem
    exact sub.trans (List.infix_append x t y)

-- Enumerate nonempty factors once so the size refers to distinct words.
private def pieces (t : List Tag) :=
  (List.range (t.length+1)).flatMap fun i =>
    (List.range (t.length+1)).map fun n => (t.drop i).take n

private theorem mem_pieces {p t : List Tag} : p ∈ pieces t ↔ p <:+: t := by
  simp only [pieces, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i,_,n,_,rfl⟩
    exact (List.take_prefix n _).isInfix.trans (List.drop_suffix i t).isInfix
  · rintro ⟨a,b,rfl⟩
    refine ⟨a.length, ?_, p.length, ?_, ?_⟩
    · simp only [List.length_append]; omega
    · simp only [List.length_append]; omega
    · rw [List.append_assoc, List.drop_left, List.take_left]

def compulsoryWords : List (List Tag) :=
  (tops.flatMap pieces).eraseDups.filter fun p => p != []

set_option maxHeartbeats 4000000 in
private theorem count : compulsoryWords.Nodup ∧ compulsoryWords.length = 89 := by
  decide +kernel

theorem exactly_89 {H d : Nat} (h₁ : 256 ≤ H) (h₂ : H ≤ 4096)
    (d₁ : 4 ≤ d) (d₂ : d ≤ 6) :
    compulsoryWords.Nodup ∧ compulsoryWords.length = 89 ∧
      ∀ p, p ∈ compulsoryWords ↔ Compulsory H d p ∧ p ≠ [] := by
  refine ⟨count.1,count.2,?_⟩
  intro p
  simp only [compulsoryWords, List.mem_filter, List.mem_eraseDups, List.mem_flatMap,
    mem_pieces, bne_iff_ne, compulsory_iff h₁ h₂ d₁ d₂]

end SmallMachine1494Symbolic
