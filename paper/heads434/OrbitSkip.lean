import OrbitCost

/-!
# Skipping a prefix on tape two through a marker

The first phase consumes any number of digits. The reader guesses
which zero begins the marker, then requires one more zero.
-/

namespace SmallMachineRank.OrbitMarker
open SmallMachineRank.Heads

private def skipReader : Reader 3 where
  init := 0
  final t := t = 2
  move s a b w t := a = none ∧ w = false ∧
    ((s = 0 ∧ t = 0) ∨ (s = 0 ∧ b = some false ∧ t = 1) ∨
     (s = 1 ∧ b = some false ∧ t = 2))

private theorem skip_ok {s t : Fin 3} {x y : List Bool} {v : ℕ}
    (p : Path skipReader s x y v t) (fin : t = 2) :
    x = [] ∧ ((s = 0 ∧ ∃ z : List Bool, y = z ++ [false,false]) ∨
               (s = 1 ∧ y = [false]) ∨ (s = 2 ∧ y = [])) := by
  induction p with
  | nil => exact ⟨rfl,.inr (.inr ⟨fin,rfl⟩)⟩
  | @step s u t a b w x y v mv edge _ ih =>
    obtain ⟨rfl,rest⟩ := ih fin
    obtain ⟨rfl,rfl,how⟩ := edge
    refine ⟨rfl,?_⟩
    rcases how with ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · obtain ⟨z,rfl⟩ : ∃ z : List Bool, y = z ++ [false,false] := by simpa using rest
      exact .inl ⟨rfl,b.toList ++ z,(List.append_assoc ..).symm⟩
    · have hy : y = [false] := by simpa using rest
      exact .inl ⟨rfl,[],by rw [hy]; rfl⟩
    · have hy : y = [] := by simpa using rest
      exact .inr (.inl ⟨rfl,by rw [hy]; rfl⟩)

private theorem skip_path (z : List Bool) :
    Path skipReader 0 [] (z ++ [false,false]) 0 2 := by
  induction z with
  | nil =>
    exact Path.step (D := skipReader) (s := 0) (u := 1) (a := none) (b := some false) (w := false)
      (Or.inr (by decide)) ⟨rfl,rfl,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
      (Path.step (D := skipReader) (s := 1) (u := 2) (a := none) (b := some false) (w := false)
        (Or.inr (by decide)) ⟨rfl,rfl,.inr (.inr ⟨rfl,rfl,rfl⟩)⟩ (.nil 2))
  | cons b z ih =>
    exact Path.step (D := skipReader) (s := 0) (u := 0) (a := none) (b := some b) (w := false)
      (Or.inr (by simp)) ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩ ih

theorem skip_cost : Cost 3 (fun x y => x = [] ∧ ∃ z : List Bool, y = z ++ [false,false]) := by
  refine ⟨skipReader,?_⟩
  intro x y
  constructor
  · rintro ⟨rfl,z,rfl⟩
    exact ⟨0,2,rfl,skip_path z⟩
  · rintro ⟨_,_,fin,path⟩
    have ok := skip_ok path fin
    simpa [skipReader] using ok

end SmallMachineRank.OrbitMarker
