import OrbitLoops

/-!
# Pairing the marker with a permitted high run

After matching complete blocks, the reader accepts one mandatory digit
and any numbers of cycles of lengths n+1 and n+2 on the second tape.
-/

namespace SmallMachineRank.OrbitMarker
open SmallMachineRank.Heads

private def oneReader : Reader 2 where
  init := 0
  final t := t = 1
  move s a b w t := s = 0 ∧ a = none ∧ b = some true ∧ w = false ∧ t = 1

private lemma one_cost : Cost 2 (fun x y => x = [] ∧ y = [true]) := by
  refine ⟨oneReader,?_⟩
  intro x y
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨0,1,rfl,.step (D := oneReader) (s := 0) (u := 1)
      (a := none) (b := some true) (w := false)
      (x := []) (y := []) (Or.inr (by simp)) ⟨rfl,rfl,rfl,rfl,rfl⟩ (.nil 1)⟩
  · rintro ⟨v,t,h,p⟩
    cases p with
    | nil => exact False.elim ((by decide : (0 : Fin 2) ≠ 1) h)
    | step _ edge tail =>
      obtain ⟨_,rfl,rfl,rfl,rfl⟩ := edge
      cases tail with
      | nil => exact ⟨rfl,rfl⟩
      | step _ next _ => exact False.elim ((by decide : (1 : Fin 2) ≠ 0) next.1)

private lemma allowed_word (n c d : ℕ) :
    List.replicate (1+c*(n+1)+d*(n+2)) true =
      [true] ++ (List.replicate (c*(n+1)) true ++ List.replicate (d*(n+2)) true) := by
  rw [Nat.add_assoc,List.replicate_add,List.replicate_add]
  rfl

private lemma allowed_cost (n : ℕ) : Cost (2+((n+1)+(n+2)))
    (fun x y => x = [] ∧ ∃ b, y = List.replicate b true ∧ TailCounter.allowed n b) := by
  obtain ⟨D,spec⟩ := one_cost.seq ((cycle_cost n).seq (cycle_cost (n+1)))
  refine ⟨D,?_⟩
  intro x y
  rw [← spec]
  constructor
  · rintro ⟨rfl,b,rfl,c,d,rfl⟩
    refine ⟨[],[true],[],_,rfl,allowed_word n c d,⟨rfl,rfl⟩,?_⟩
    exact ⟨[],_,[],_,rfl,rfl,⟨rfl,c,rfl⟩,⟨rfl,d,rfl⟩⟩
  · rintro ⟨x₁,y₁,x₂,y₂,rfl,rfl,⟨rfl,rfl⟩,
      x₃,y₃,x₄,y₄,rfl,rfl,⟨rfl,c,rfl⟩,⟨rfl,d,rfl⟩⟩
    exact ⟨rfl,_,(allowed_word n c d).symm,c,d,rfl⟩

/-- Match complete blocks on the second tape against the first tape,
then check the prescribed set of terminal lengths on the second tape. -/
theorem body_cost (n : ℕ) : Cost (3*n+6) (fun x y => ∃ r b : ℕ,
    x = List.replicate (r*(n+1)) true ∧
    y = TailCounter.blocks n r ++ List.replicate b true ∧ TailCounter.allowed n b) := by
  rw [show 3*n+6 = (n+1)+(2+((n+1)+(n+2))) by omega]
  obtain ⟨D,spec⟩ := (match_cost n).seq (allowed_cost n)
  refine ⟨D,?_⟩
  intro x y
  rw [← spec]
  constructor
  · rintro ⟨r,b,rfl,rfl,ok⟩
    exact ⟨_,_,[],_,(List.append_nil _).symm,rfl,⟨r,rfl,rfl⟩,⟨rfl,b,rfl,ok⟩⟩
  · rintro ⟨x₁,y₁,x₂,y₂,rfl,rfl,⟨r,rfl,rfl⟩,⟨rfl,b,rfl,ok⟩⟩
    exact ⟨r,b,List.append_nil _,rfl,ok⟩

end SmallMachineRank.OrbitMarker
