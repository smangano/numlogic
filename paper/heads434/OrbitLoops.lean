import OrbitCost
import TailCounter

/-!
# Paired blocks and single-tape cycles

A reader of n+1 states checks blocks of n ones and a chosen final bit
on the second tape. At each move the first tape supplies one symbol or
stays still, depending on the fixed mode of the reader.
-/

namespace SmallMachineRank.OrbitMarker
open SmallMachineRank.Heads

private def loopReader (n : ℕ) (a : Option Bool) (z : Bool) : Reader (n+1) where
  init := 0
  final t := t = 0
  move s i j w t := i = a ∧ w = false ∧
    ((s.val = n ∧ j = some z ∧ t = 0) ∨
     (j = some true ∧ t.val = s.val+1))

private def leftWord (a : Option Bool) (m : ℕ) : List Bool :=
  match a with
  | none => []
  | some b => List.replicate m b

private lemma left_zero (a : Option Bool) : leftWord a 0 = [] := by cases a <;> rfl

private lemma left_add (a : Option Bool) (m n : ℕ) :
    leftWord a (m+n) = leftWord a m ++ leftWord a n := by
  cases a with
  | none => rfl
  | some b => exact List.replicate_add m n b

private lemma left_one (a : Option Bool) : leftWord a 1 = a.toList := by cases a <;> rfl

private def rightWord (n : ℕ) (z : Bool) (r : ℕ) : List Bool :=
  (List.replicate r (List.replicate n true ++ [z])).flatten

variable {n : ℕ} {a : Option Bool} {z : Bool} {x y : List Bool} {v : ℕ} {s t : Fin (n+1)}

private theorem read_loop (p : Path (loopReader n a z) s x y v t) (done : t = 0) :
    ∃ r : ℕ, leftWord a s.val ++ x = leftWord a (r*(n+1)) ∧
      List.replicate s.val true ++ y = rightWord n z r := by
  induction p with
  | nil s =>
    subst s
    exact ⟨0,by simp [left_zero],by simp [rightWord]⟩
  | @step s u t i j w x y v mv edge rest ih =>
    obtain ⟨r,hx,hy⟩ := ih done
    obtain ⟨rfl,rfl,branch⟩ := edge
    rcases branch with ⟨sn,rfl,rfl⟩ | ⟨rfl,us⟩
    · simp only [Fin.val_zero,left_zero,List.nil_append,List.replicate_zero] at hx hy
      refine ⟨r+1,?_,?_⟩
      · rw [Nat.succ_mul,Nat.add_comm (r*(n+1)),left_add _ (n+1),left_add _ n 1,
          sn,left_one,List.append_assoc,hx]
      · rw [sn,rightWord,List.replicate_succ,List.flatten_cons,
          List.append_assoc,hy]
        rfl
    · refine ⟨r,?_,?_⟩
      · rwa [us,left_add _ _ 1,left_one,List.append_assoc] at hx
      · rw [us,List.replicate_add,List.append_assoc] at hy
        exact hy

private theorem finish_loop (s : Fin (n+1)) (d : ℕ) (remain : s.val+d = n) :
    ∃ v, Path (loopReader n a z) s (leftWord a (d+1))
      (List.replicate d true ++ [z]) v 0 := by
  induction d generalizing s with
  | zero =>
    rw [left_one,← List.append_nil a.toList]
    exact ⟨_,.step (D := loopReader n a z) (s := s) (u := 0) (a := a) (b := some z) (x := []) (y := []) (w := false)
      (Or.inr (by simp)) ⟨rfl,rfl,Or.inl ⟨by omega,rfl,rfl⟩⟩ (.nil 0)⟩
  | succ d ih =>
    let u : Fin (n+1) := ⟨s.val+1,by omega⟩
    obtain ⟨v,p⟩ := ih u (by dsimp [u]; omega)
    rw [Nat.add_comm (d+1) 1,left_add _ 1,left_one,List.replicate_succ,List.cons_append]
    exact ⟨_,.step (a := a) (b := some true) (w := false) (Or.inr (by simp))
      ⟨rfl,rfl,Or.inr ⟨rfl,rfl⟩⟩ p⟩

private theorem loop_cost (n : ℕ) (a : Option Bool) (z : Bool) :
    Cost (n+1) (fun x y => ∃ r : ℕ, x = leftWord a (r*(n+1)) ∧ y = rightWord n z r) := by
  refine ⟨loopReader n a z,?_⟩
  intro x y
  constructor
  · rintro ⟨r,rfl,rfl⟩
    induction r with
    | zero =>
      rw [Nat.zero_mul,left_zero]
      exact ⟨0,0,rfl,.nil 0⟩
    | succ r ih =>
      obtain ⟨v,t,done,p⟩ := ih
      obtain ⟨w,l⟩ := finish_loop (a := a) (z := z) (0 : Fin (n+1)) n (by simp)
      rw [Nat.succ_mul,Nat.add_comm (r*(n+1)),left_add,
        rightWord,List.replicate_succ,List.flatten_cons]
      exact ⟨_,t,done,Heads.append l p⟩
  · rintro ⟨v,t,done,p⟩
    obtain ⟨r,hx,hy⟩ := read_loop p done
    change leftWord a 0 ++ x = _ at hx
    exact ⟨r,by simpa only [left_zero,List.nil_append] using hx,hy⟩

private lemma right_blocks (n r : ℕ) : rightWord n false r = TailCounter.blocks n r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [TailCounter.blocks,← ih]
    unfold rightWord
    rw [List.replicate_succ',List.flatten_append,List.flatten_singleton,List.append_assoc]

private lemma right_cycle (n r : ℕ) : rightWord n true r = List.replicate (r*(n+1)) true := by
  induction r with
  | zero => simp [rightWord]
  | succ r ih =>
    rw [rightWord,List.replicate_succ,List.flatten_cons,Nat.succ_mul,
      Nat.add_comm (r*(n+1)),List.replicate_add,List.replicate_succ']
    rw [← ih]
    rfl

/-- Match runs of ones against whole marked blocks. -/
theorem match_cost (n : ℕ) :
    Cost (n+1) (fun x y => ∃ r : ℕ, x = List.replicate (r*(n+1)) true ∧
      y = TailCounter.blocks n r) := by
  simpa only [leftWord,right_blocks] using loop_cost n (some true) false

/-- Consume a multiple of n+1 ones on the second tape alone. -/
theorem cycle_cost (n : ℕ) :
    Cost (n+1) (fun x y => x = [] ∧ ∃ r : ℕ, y = List.replicate (r*(n+1)) true) := by
  simpa only [leftWord,right_cycle,exists_and_left] using loop_cost n none true

end SmallMachineRank.OrbitMarker
