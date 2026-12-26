import SmallMachine1494Branch

/-!
# One parallel substitution per 1494 record-tree edge cannot work

Fix a finite auxiliary alphabet, an endomorphism h, and a final morphism c
into scanner words. Both may erase letters. The digit of a whole word is
the action of its scanners on the zero bit. The two possible actions are
identity and flip. Recording one bit per letter therefore suffices.

This specializes the finite transformation argument of Sprunger, Tune,
Endrullis and Moss, *Eigenvalues and Transduction of Morphic Sequences*,
Definition 21 and Lemma 22, p. 8, to the 1494 output bit. It concerns
consecutive generations. An aperiodic schedule of different substitutions
or a different ordering of the generated words requires a separate argument.
-/

namespace SmallMachine1494Substitution
open SmallMachineSlow SmallMachineGrowth SmallMachine1494RecordTree
open SmallMachine1494Productive SmallMachine1494Branch
open SmallMachine1494Replay (pigeon)

variable {q : Nat} (h : Fin q → List (Fin q)) (c : Fin q → Word)

/-- Apply h in parallel n times, then replace each letter by its c image. -/
def image : Nat → List (Fin q) → Word
  | 0, s => s.flatMap c
  | n+1, s => image n (s.flatMap h)

private theorem image_append (n : Nat) (s t : List (Fin q)) :
    image h c n (s ++ t) = image h c n s ++ image h c n t := by
  induction n generalizing s t with
  | zero => exact List.flatMap_append
  | succ n ih => rw [image,image,image,List.flatMap_append,ih]

private theorem final_append (u v : Word) (b : Nat) :
    (feed 1494 (u ++ v) b).2 = (feed 1494 v (feed 1494 u b).2).2 := by
  induction u generalizing b with
  | nil => rfl
  | cons q u ih => exact ih _

private theorem complementary (v : Word) :
    (feed 1494 v 0).2 + (feed 1494 v 1).2 = 1 := by
  induction v with
  | nil => rfl
  | cons q v ih =>
    have flip : ∀ a : State,
        (out 1494 a (low 0) = 0 ∧ out 1494 a (low 1) = 1) ∨
        (out 1494 a (low 0) = 1 ∧ out 1494 a (low 1) = 0) := by decide +kernel
    simp only [feed]
    rcases flip q with ⟨z,o⟩ | ⟨o,z⟩
    · rwa [z,o]
    · rwa [z,o,Nat.add_comm]

theorem digit_append (u v : Word) :
    digit (u ++ v) = if digit u = 0 then digit v else 1 - digit v := by
  unfold digit
  rw [final_append]
  have := feed_bit 1494 u 0 (by decide)
  have := complementary v
  split
  · rename_i e; rw [e]
  · rw [show (feed 1494 u 0).2 = 1 by omega]; omega

/-- Encode the q letter actions in q bits. -/
private def encode : (n : Nat) → (Fin n → Bit) → Nat
  | 0, _ => 0
  | n+1, f => (f 0).val + 2 * encode n (fun i => f i.succ)

private theorem encode_lt (n : Nat) (f : Fin n → Bit) : encode n f < 2^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode,Nat.pow_succ]
    have := ih (fun i => f i.succ)
    omega

private theorem encode_inj (n : Nat) (f g : Fin n → Bit)
    (e : encode n f = encode n g) : f = g := by
  induction n with
  | zero => funext a; exact Fin.elim0 a
  | succ n ih =>
    rw [encode,encode] at e
    have tail := ih (fun i => f i.succ) (fun i => g i.succ) (by omega)
    funext a
    refine Fin.cases (Fin.ext (by omega)) (fun i => ?_) a
    exact congrFun tail i

private def action (n : Nat) (a : Fin q) : Bit :=
  ⟨digit (image h c n [a]), feed_bit 1494 _ 0 (by decide)⟩

private theorem same_actions {i j : Nat} (e : action h c i = action h c j)
    (s : List (Fin q)) : digit (image h c i s) = digit (image h c j s) := by
  have nil (n : Nat) : image h c n [] = [] := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  induction s with
  | nil => rw [nil,nil]
  | cons a s ih =>
    have head : digit (image h c i [a]) = digit (image h c j [a]) :=
      congrArg Fin.val (congrFun e a)
    rw [show a::s = [a] ++ s by rfl,image_append,image_append,digit_append,
      digit_append,head,ih]

/-- One preperiod and period work for every seed simultaneously. -/
theorem periodic_digit :
    ∃ t p : Nat, 0 < p ∧ t+p ≤ 2^q ∧ ∀ (n : Nat) (s : List (Fin q)),
      digit (image h c (t+n+p) s) = digit (image h c (t+n) s) := by
  obtain ⟨i,j,lt,le,e⟩ := pigeon (2^q) (fun n => encode q (action h c n))
    (fun _ _ => encode_lt _ _)
  refine ⟨i,j-i,by omega,by omega,?_⟩
  intro n
  induction n with
  | zero =>
    rw [Nat.add_zero,Nat.add_sub_of_le (Nat.le_of_lt lt)]
    exact same_actions h c (encode_inj _ _ _ e.symm)
  | succ n ih =>
    intro s
    rw [show i+(n+1)+(j-i) = i+n+(j-i)+1 by omega]
    exact ih (s.flatMap h)

/-- No branch can be generated this way, even starting at a later node. -/
theorem no_chain (s : List (Fin q)) (start : Node (image h c 0 s))
    (eq : ∀ n, up (image h c (n+1) s) = 0 :: image h c n s) : False := by
  let P : Word → Prop := fun w => ∃ i, w = image h c i s
  have ext : Continues P := by
    rintro w ⟨i,rfl⟩
    exact ⟨_,⟨i+1,rfl⟩,eq i⟩
  have nodes (i) : Node (image h c i s) := by
    induction i with
    | zero => exact start
    | succ i ih => exact child ih (automatic ext ⟨_,rfl⟩) (eq i)
  obtain ⟨t,p,hp,_,rep⟩ := periodic_digit h c
  apply no_period (fun i => image h c (t+i) s) (fun _ => nodes _) (fun i => eq (t+i)) hp
  intro i
  rw [show t+(i+p+1) = t+(i+1)+p by omega]
  exact rep _ s

/-- The root equation alone is enough. Reachability follows from extension. -/
theorem no_root (s : List (Fin q)) (start : image h c 0 s = [1])
    (eq : ∀ n, up (image h c (n+1) s) = 0 :: image h c n s) : False :=
  no_chain h c s (by rw [start]; exact root) eq

end SmallMachine1494Substitution
