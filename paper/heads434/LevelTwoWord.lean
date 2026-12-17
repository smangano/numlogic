import LevelTwo

/-!
# Converting protected runs of ones to observations

A mixed pair has one all-ones word and a second word with runs of ones
on both ends. Either word can be the all-ones word.
-/

namespace SmallMachineRank.Depth
open SmallMachineRegular (width)
open SmallMachineU (mersenne_width_input)
open SmallMachineU.EnvelopeLower

abbrev run1 (a : ℕ) := List.replicate a true
def Plain (x : List Bool) := x = run1 x.length
def Rim (b h : ℕ) (x : List Bool) := ∃ m : List Bool, x = run1 b ++ m ++ run1 h
def Mixed (b h : ℕ) (x y : List Bool) :=
  (Rim b h x ∧ Plain y) ∨ (Plain x ∧ Rim b h y)

lemma join_run (a b : ℕ) : run1 a ++ run1 b = run1 (a+b) := by
  simp [run1]

lemma plain_parts {l r : List Bool} (hp : Plain (l ++ r)) : Plain l ∧ Plain r := by
  unfold Plain at *
  rw [List.length_append,← join_run] at hp
  exact (List.append_inj hp (by simp [run1]))

lemma plain_rim {b k : ℕ} {x : List Bool} (hp : Plain x) (le : b+k ≤ x.length) :
    Rim b k x := by
  refine ⟨run1 (x.length-(b+k)),?_⟩
  rw [join_run,join_run,show b+(x.length-(b+k))+k = x.length by omega]
  exact hp

lemma rim_longer {b k h : ℕ} {m : List Bool} (le : k ≤ h) :
    Rim b k (run1 b ++ m ++ run1 h) := by
  refine ⟨m ++ run1 (h-k),?_⟩
  rw [List.append_assoc, List.append_assoc, List.append_assoc, join_run,Nat.sub_add_cancel le]

lemma rim_of_ends {x : List Bool} {b h : ℕ} (le : b+h ≤ x.length)
    (lo : x.take b = run1 b) (hi : x.drop (x.length-h) = run1 h) : Rim b h x := by
  refine ⟨(x.drop b).take (x.length-h-b),?_⟩
  rw [← lo,← hi,List.append_assoc,← show b+(x.length-h-b) = x.length-h by omega,
      Nat.add_sub_cancel_left,← List.drop_drop,List.take_append_drop,List.take_append_drop]

lemma rim_number {b k : ℕ} {x : List Bool} (hk : 0 < k) (hx : Rim b k x) :
    ∃ u : ℕ, 0 < u ∧ bits u = x ∧ width u = x.length ∧
      SameEnds k (fun _ => b) u (2^x.length-1) := by
  obtain ⟨m,rfl⟩ := hx
  have last : (run1 b ++ m ++ run1 k).getLast? = some true := by
    rw [List.getLast?_append,List.getLast?_replicate,ite_eq_right hk.ne']
    rfl
  obtain ⟨u,hu,word⟩ := of_bits _ last
  have size := (bits_length u).symm.trans (congrArg List.length word)
  refine ⟨u,hu,word,size,?_⟩
  unfold SameEnds
  rw [word,size,mersenne_width_input,unary_bits]
  have len : (run1 b ++ m ++ run1 k).length = b+m.length+k := by simp [run1,Nat.add_assoc]
  dsimp only
  rw [len,List.take_replicate,min_eq_left (by omega),List.drop_replicate,
    Nat.add_sub_cancel,show b+m.length+k-(b+m.length) = k by omega]
  rw [List.drop_left' (by simp [run1]),List.append_assoc,List.take_left' (by simp [run1])]
  exact ⟨rfl,rfl,rfl⟩

end SmallMachineRank.Depth
