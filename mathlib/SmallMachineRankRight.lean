import SmallMachineRankBasinGuard

/-!
# A fixed low boundary for the free high digits

Choose a guard from a minimal principal right ideal of the finite
monoid of comparison relations. Once the guard has been read, any
word can follow it. A bounded correction at the high end restores
the same relation, leaving the lower boundary of the word fixed.

Combining this with the bounded offset theorem gives a family of
seeds in which each successive free bit has a specified position.
-/
namespace SmallMachineRank.Entropy
open SmallMachineRegular SmallMachineU.EnvelopeLower SmallMachineRank.Low

variable {q : ℕ} (D : DFA Bool q)

private noncomputable def ideal (w : List Bool) : Finset (Fin q → Fin q → Prop) := by
  classical
  exact Finset.univ.filter (fun r => ∃ b : List Bool, Link D (w ++ b) = r)

private theorem mem_ideal {w : List Bool} {r : Fin q → Fin q → Prop} :
    r ∈ ideal D w ↔ ∃ b : List Bool, Link D (w ++ b) = r := by
  classical
  simp [ideal]

private theorem join {u u' v v' : List Bool}
    (a : Link D u = Link D u') (b : Link D v = Link D v') :
    Link D (u ++ v) = Link D (u' ++ v') := by
  funext i k
  rw [link_append,link_append,a,b]

/-- Choose a word with the fewest distinct comparison relations attainable
by extending it. No extension can shrink that set any further. -/
theorem minimal_right :
    ∃ w : List Bool, ∀ v : List Bool, ∃ b : List Bool, Link D (w ++ v ++ b) = Link D w := by
  classical
  have ex : ∃ n : ℕ, ∃ w : List Bool, (ideal D w).card = n := ⟨_,[],rfl⟩
  obtain ⟨w,h⟩ := Nat.find_spec ex
  refine ⟨w,?_⟩
  intro v
  have same : ideal D (w ++ v) = ideal D w := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨b,hb⟩ := (mem_ideal D).mp hr
      exact (mem_ideal D).mpr ⟨v ++ b,by rwa [← List.append_assoc]⟩
    rw [h]
    exact Nat.find_min' ex ⟨w ++ v,rfl⟩
  rw [← mem_ideal,same,mem_ideal]
  exact ⟨[],by rw [List.append_nil]⟩

def Returns (C : ℕ) (u : List Bool) : Prop :=
  ∀ v : List Bool, ∃ b : List Bool, b.length ≤ C ∧ b.getLast? = some true ∧
    Link D (u ++ v ++ b) = Link D u

/-- Both the guard and each correction end in a one. The bound on
the correction is independent of the length and contents of v. -/
theorem right_guard :
    ∃ u : List Bool, u.getLast? = some true ∧ ∃ C : ℕ, Returns D C u := by
  obtain ⟨w,restore⟩ := minimal_right D
  obtain ⟨n,short⟩ := shorten D (fun _ => True)
  refine ⟨w ++ [true],by rw [List.getLast?_append]; rfl,n+1,?_⟩
  intro v
  obtain ⟨b,eq⟩ := restore ([true] ++ v)
  obtain ⟨z,_,len,ez⟩ := short b trivial
  refine ⟨z ++ [true],by simpa using len,by rw [List.getLast?_append]; rfl,?_⟩
  rw [← List.append_assoc (w ++ [true] ++ v),List.append_assoc w [true]]
  exact join D ((join D (u:=w ++ ([true] ++ v)) rfl ez.symm).trans eq) rfl

/-- A guard that admits a correction on the right also gives the
two-sided corrections needed by the offset density theorem. -/
theorem left_wraps {u : List Bool} {C : ℕ} (restore : Returns D C u) (l : List Bool) :
    Guard.Wraps D ((l ++ u).length+C) (l ++ u) := by
  intro v
  obtain ⟨b,len,last,eq⟩ := restore v
  refine ⟨l ++ u,b,Nat.add_le_add_left len _,last,?_⟩
  rw [List.append_assoc l,List.append_assoc l]
  exact join D rfl eq

private theorem correction {u f : List Bool} {C : ℕ} (restore : Returns D C u)
    (valid : Valid f) (v : List Bool) :
    ∃ b : List Bool, b.length ≤ C+f.length ∧ b.getLast? = some true ∧
      Link D (u ++ v ++ b) = Link D (u ++ f) := by
  obtain ⟨z,len,last,eq⟩ := restore v
  refine ⟨z ++ f,by rw [List.length_append]; omega,?_,?_⟩
  · rcases valid with rfl | h
    · rwa [List.append_nil]
    rw [List.getLast?_append,h]
    rfl
  rw [← List.append_assoc]
  exact join D eq rfl

/-- The guard u and bound B are fixed before the width target W.
After W we fix the lower a bits, including u. Every free middle v now
starts at precisely bit a. Only the terminal correction b depends on v. -/
theorem right_family {R : Rel}
    (ok : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y))
    (wf : WellFounded (Edge R)) :
    ∃ u : List Bool, u.getLast? = some true ∧ ∃ B : ℕ, u.length ≤ B ∧ ∀ W : ℕ,
      ∃ V c t : ℕ, W ≤ V ∧ V ≤ W+B ∧
        0 < c ∧ c < 2^V ∧ c ≤ B ∧ t ≤ B ∧ mag c t = 1 ∧
        let a := V + u.length
        let X := (value u + 1)*2^V - c
        0 < X ∧ X < 2^a ∧ ∀ v : List Bool, ∃ b : List Bool,
          b.length ≤ B ∧ b.getLast? = some true ∧
          let x := X + 2^a * (value v + 2^v.length * value b)
          0 < x ∧ width x = a + v.length + b.length ∧
          ∀ y, 0 < y → Guard.Padded u q (width x) (bits y) → ¬R x y := by
  obtain ⟨u,last,C,restore⟩ := right_guard D
  obtain ⟨n,pick⟩ := Guard.bounded_word D ok wf
  obtain ⟨K,offsets⟩ := Basin.bounded_offsets D
  refine ⟨u,last,u.length+C+n+K,by omega,?_⟩
  intro W
  obtain ⟨l,f,j,_,lf,lo,hi,valid,safe⟩ := pick u last W
  obtain ⟨d,c,t,ed,ld,pos,cap,small,sum,ht,hit⟩ := offsets _ (left_wraps D restore l)
  have lt := Nat.lt_of_lt_of_le small
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left d.length j))
  refine ⟨j+d.length,c,t,by omega,by omega,pos,lt,by omega,by omega,hit,?_⟩
  intro a X
  let p := d ++ List.replicate j true ++ u
  have lp : p.length = a := by
    simp only [p,a,List.length_append,List.length_replicate]
    omega
  have vp : value p = X := by
    unfold p
    rw [marked_value,show 2^d.length-value d = c by omega]
  have positive : 0 < X := by
    have canonical : p.getLast? = some true := by
      unfold p
      rw [List.getLast?_append,last]
      rfl
    obtain ⟨z,hz,e⟩ := of_bits p canonical
    rwa [← vp,← e,value_bits]
  have bound := value_bound p
  rw [vp,lp] at bound
  refine ⟨positive,bound,?_⟩
  intro v
  obtain ⟨b,len,hb,eb⟩ := correction D restore valid v
  refine ⟨b,by omega,hb,?_⟩
  intro x
  have canonical : (p ++ v ++ b).getLast? = some true := by
    rw [List.getLast?_append,hb]
    rfl
  obtain ⟨z,hz,e⟩ := of_bits _ canonical
  have eq : z = x := by
    rw [← value_bits z,e,List.append_assoc,value_append,vp,lp,value_append]
  rw [← eq]
  refine ⟨hz,?_,Guard.no_lower D ok hz ?_⟩
  · rw [← bits_length,e,List.length_append,List.length_append,lp]
  rw [e]
  apply Guard.exclusion_of_link D safe
  rw [show l ++ Guard.block u j ++ f = (l ++ u) ++ List.replicate j true ++ (u ++ f)
        by simp only [Guard.block,List.append_assoc],
      show p ++ v ++ b = d ++ List.replicate j true ++ (u ++ v ++ b)
        by simp only [p,List.append_assoc]]
  exact join D (join D ed.symm rfl) eb.symm

end SmallMachineRank.Entropy
