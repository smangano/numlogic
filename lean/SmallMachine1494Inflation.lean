import SmallMachine1494RecordBand

/-!
# Blank-preserving uniform substitutions on the 1494 record tree

Write T for feeding one zero column. Even on one finite path starting
at B, the words at depths d, 2d and 3d cannot be the images of the
first three words under a common d-uniform substitution sending A to
d copies of A, for d ≥ 2. No reachability or height tests are needed.
-/

namespace SmallMachine1494Inflation
open SmallMachineSlow SmallMachineGrowth SmallMachine1494Top
open SmallMachine1494RecordTree SmallMachine1494RecordBand
open SmallMachine1494RegularNode (same_width)
open SmallMachineCopyRaw (orbit orbit_pos width_rule)

/-- Only the first N levels are constrained, starting with level 1. -/
structure Path (w : Nat → List State) (N : Nat) : Prop where
  root : w 1 = [1]
  edge : ∀ i, 1 ≤ i → i < N → up (w (i+1)) = 0 :: w i

variable {w : Nat → List State} {N : Nat}

theorem Path.length (p : Path w N) {n : Nat} (hn : 1 ≤ n) (le : n ≤ N) :
    (w n).length = n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n = 0
    · rw [z,p.root]; rfl
    have h := length_up (w (n+1))
    rw [p.edge n (by omega) (by omega),List.length_cons,ih (by omega) (by omega)] at h
    exact h.symm

/-- Along a diagonal the prefix loses one bit per parent step, down to zero. -/
theorem Path.project (p : Path w N) (n i d : Nat) (hn : 1 ≤ n) (le : n+d ≤ N) :
    height ((w n).take i) = height ((w (n+d)).take (i+d)) - d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ih (by omega),prefix_step (p.edge (n+d) (by omega) (by omega)),
      ← Nat.add_assoc,← Nat.add_assoc]
    omega

theorem Path.height_eq (p : Path w N) {n : Nat} (hn : 1 ≤ n) (le : n ≤ N) :
    height (w n) = n+1 := by
  have h := p.project 1 1 (n-1) (by decide) (by omega)
  rw [show 1+(n-1) = n by omega,p.root,show ([1] : List State).take 1 = [1] by rfl,
    List.take_of_length_le
    (show (w n).length ≤ n from Nat.le_of_eq (p.length hn le))] at h
  rw [show height ([1] : List State) = 2 by decide +kernel] at h
  omega

/-- The alternative ABC at level 3 has no preimage at level 4. -/
theorem Path.forced (p : Path w N) (le : 4 ≤ N) :
    w 2 = [2,0] ∧ w 3 = [0,1,1] := by
  have e₁ := p.edge 1 (by decide) (by omega)
  have e₂ := p.edge 2 (by decide) (by omega)
  have e₃ := p.edge 3 (by decide) (by omega)
  rw [p.root] at e₁
  have l₂ := p.length (n := 2) (by decide) (by omega)
  have l₃ := p.length (n := 3) (by decide) (by omega)
  have l₄ := p.length (n := 4) (by decide) le
  generalize w 2 = x at *
  generalize w 3 = y at *
  generalize w 4 = z at *
  obtain ⟨a,b,rfl⟩ : ∃ a b, x = [a,b] :=
    ⟨_,_,List.eq_getElem_of_length_eq_two _ l₂⟩
  have first : [a,b] = [2,0] :=
    (by decide +kernel : ∀ a b : State, up [a,b] = [0,1] → [a,b] = [2,0]) a b e₁
  rw [first] at e₂
  refine ⟨first,?_⟩
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, y = [a,b,c] :=
    ⟨_,_,_,List.eq_getElem_of_length_eq_three _ l₃⟩
  have alt : [a,b,c] = [0,1,1] ∨ [a,b,c] = [0,1,2] :=
    (by decide +kernel : ∀ a b c : State, up [a,b,c] = [0,2,0] →
      [a,b,c] = [0,1,1] ∨ [a,b,c] = [0,1,2]) a b c e₂
  rcases alt with h|h
  · exact h
  rw [h] at e₃
  obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, z = [a,b,c,d] :=
    ⟨_,_,_,_,List.eq_getElem_of_length_eq_four _ l₄⟩
  exact ((by decide +kernel : ∀ a b c d : State, up [a,b,c,d] ≠ [0,0,1,2]) a b c d e₃).elim

private theorem zeros (n x : Nat) :
    stack 1494 (List.replicate n 0) x = orbit x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ',stack_append,ih]; rfl

private theorem blank_height (n : Nat) (v : List State) :
    height (List.replicate n 0 ++ v) = height v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold height at *
    rw [List.replicate_succ,List.cons_append,stack,scan_zero,
      show flush 1494 0 = 0 by rfl,ih]

/-- The raw trajectory starts 1,7,29,11. The third tick loses a bit
and no later tick gains more than two. -/
theorem missed (n : Nat) (long : 3 ≤ n) : width (orbit 1 n) < 2*n+1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases small : n = 2
    · subst n; decide +kernel
    specialize ih (by omega)
    rw [same_width] at ih
    rw [same_width,orbit]
    have := width_rule (orbit_pos (by decide : 0 < 1) n)
    omega

/-- Only the three inflated words must lie at the indicated locations
on the path. There is no requirement on the other images of h. -/
theorem no_inflation (d : Nat) (big : 2 ≤ d) (p : Path w (3*d))
    (h : State → List State) (blank : h 0 = List.replicate d 0)
    (inflate : ∀ i, 1 ≤ i → i ≤ 3 → w (i*d) = (w i).flatMap h) : False := by
  obtain ⟨second,third⟩ := p.forced (by omega)
  have b := inflate 1 (by decide) (by decide)
  have ca := inflate 2 (by decide) (by decide)
  have abb := inflate 3 (by decide) (by decide)
  simp only [Nat.one_mul,p.root,second,third,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,blank] at b ca abb
  by_cases two : d = 2
  · subst d
    have check := p.height_eq (n := 3*2) (by decide) (by decide)
    rw [abb,← b,second] at check
    exact (by decide +kernel :
      height ([0,0,2,0,2,0] : List State) ≠ 7) check
  -- Projecting the first 2d letters of h(ABB) by d steps leaves h(C).
  have lb := p.length (n := d) (by omega) (by omega)
  rw [b] at lb
  have lc := p.length (n := 2*d) (by omega) (by omega)
  rw [ca,List.length_append,List.length_replicate] at lc
  have lc' : (h 2).length = d := by omega
  have cut := p.project (2*d) d d (by omega) (by omega)
  rw [show 2*d+d = 3*d by omega,ca,abb,show d = (h 2).length from lc'.symm,
    List.take_left] at cut
  rw [lc',← List.append_assoc,show d+d = (List.replicate d (0 : State) ++ h 1).length by
    simp [lb],List.take_left,blank_height] at cut
  have hb := p.height_eq (n := d) (by omega) (by omega)
  rw [b] at hb
  rw [hb] at cut
  have hc : width (stack 1494 (h 2) 0) = 1 := by
    change height (h 2) = 1
    omega
  rw [same_width] at hc
  have value : stack 1494 (h 2) 0 = 1 := (SmallMachineRegular.width_one
    (SmallMachineRegular.width_pos.mp (by omega))).mp hc
  -- Thus h(CA) runs d raw scans on the one-bit input 1.
  have left := p.height_eq (n := 2*d) (by omega) (by omega)
  rw [ca,height,stack_append,value,zeros] at left
  exact (Nat.ne_of_lt (missed d (by omega))) left

end SmallMachine1494Inflation
