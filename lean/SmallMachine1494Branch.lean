import SmallMachine1494Productive
import SmallMachine1494RecordBlocks

/-!
# No periodic stream of appended bits on a branch of the 1494 tree

Any record node is the exact high part of a shifted width record. A child
appends one bit to this high part. Transfer the bounds on repeated blocks
and strings of zeros to these high parts, including the all-zero tail case.
-/

namespace SmallMachine1494Branch
open SmallMachineSlow SmallMachineGrowth SmallMachine1494Top
open SmallMachine1494RecordTree SmallMachine1494Productive SmallMachine1494Replay
open SmallMachine1494RecordBlocks SmallMachine1494LateRecord
open SmallMachineCopyRaw (hf)

def value (w : Word) := stack 1494 w 0
def digit (w : Word) := (feed 1494 w 0).2

theorem append_digit {v w : Word} (e : up v = 0::w) :
    value v = 2 * value w + digit v := by
  have h := stack_step hf v 0
  change value v = digit v + 2 * stack 1494 (up v) 0 at h
  rw [e,stack,scan_zero,show flush 1494 0 = 0 by rfl,Nat.add_comm] at h
  exact h

/-- Obtain the actual terminal row, including its exact offset above the cut. -/
theorem realize {w : Word} (a : Node w) :
    ∃ x n c, Record x n ∧ w.length = n+1 ∧
      run 1494 x (n+1) / 2^c = value w ∧
      width (run 1494 x (n+1)) = c + width (value w) := by
  obtain ⟨⟨s,h⟩,last,early⟩ := a
  cases len : w.length with
  | zero =>
    rw [List.length_eq_zero_iff.mp len] at last
    exact (by decide +kernel : ¬ height [] = 1) last |>.elim
  | succ n =>
    rw [len] at h last
    obtain ⟨r,lo,col⟩ := prepare (n+1) s 0
    rw [h] at col
    have small := congrArg width lo
    rw [width_high,width_zero] at small
    have result := (SmallMachine1494Replay.test
      (x := 2^(n+1)*r) (c := s.length) (n := n) (by omega)).mp (by
        rw [col]
        intro i hi
        have := early i (by omega)
        unfold height at *
        omega)
    have top := prefix_high (2^(n+1)*r) s.length (n+1) (n+1) (by omega)
    rw [Nat.add_sub_cancel,col,List.take_of_length_le (by omega),lo] at top
    refine ⟨_,_,_,result.1,rfl,top,?_⟩
    unfold value
    rw [← top,width_high]
    omega

theorem node_blocks {w : Word} (a : Node w) {m k d : Nat}
    (b : Blocks (value w) 0 m k) (pos : 0 < m) (triple : m%3 = 0)
    (ht : width (value w) = k*m + d) : k < d+m := by
  obtain ⟨x,n,c,r,len,e,size⟩ := realize a
  have h : width (value w) = w.length+1 := a.2.1
  by_cases z : k = 0
  · omega
  have le : m ≤ k*m := Nat.le_mul_of_pos_left _ (by omega)
  apply record_copies (l := c) r _ pos triple (by omega) (by omega)
  simpa [Blocks,e] using b

theorem node_marker {w : Word} (a : Node w) {k d : Nat}
    (b : Marker k (value w)) (ht : width (value w) = k+1+d) : k = 0 ∨ k < d := by
  obtain ⟨x,n,c,r,len,e,size⟩ := realize a
  have h : width (value w) = w.length+1 := a.2.1
  exact record_zeros (l := c) r (by rwa [e]) (by omega) (by omega)

/-- For any positive row, count the zeros below its lowest one. -/
private theorem lowest {y : Nat} (pos : 0 < width y) : ∃ k, Marker k y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    have nz : y ≠ 0 := by intro e; rw [e,width_zero] at pos; omega
    by_cases h : y%2 = 1
    · exact ⟨0,h⟩
    have p : 0 < width (y/2) := by
      apply Nat.lt_of_not_ge; intro bad
      have := width_le_iff.mp (show width (y/2) ≤ 0 by omega)
      simp at this
      omega
    obtain ⟨k,b⟩ := ih (y/2) (by omega) p
    exact ⟨k+1,by rw [Marker]; exact ⟨by omega,b⟩⟩

private theorem zeros {y k : Nat} (b : Marker k y) (i : Nat) :
    Marker (k+i) (2^i * y) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [← Nat.add_assoc,Nat.pow_succ',Nat.mul_assoc,Marker]
    simp [ih]

/-- A sequence of nodes, possibly skipping intermediate depths, cannot
append the same m-bit block forever. -/
theorem no_chunks (w : Nat → Word) (nodes : ∀ i, Node (w i)) {m b : Nat}
    (pos : 0 < m) (triple : m%3 = 0) (small : b < 2^m)
    (lengths : ∀ i, (w i).length = i*m + (w 0).length)
    (repeatBlock : ∀ i, value (w (i+1)) = b + 2^m * value (w i)) : False := by
  let d := (w 0).length+1
  have ht (i) : width (value (w i)) = i*m + d := by
    change height (w i) = _
    rw [(nodes i).2.1,lengths,Nat.add_assoc]
  by_cases zero : b = 0
  · have form (i) : value (w i) = 2^(i*m) * value (w 0) := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [repeatBlock,zero,Nat.zero_add,ih,Nat.succ_mul,Nat.add_comm (i*m),
          Nat.pow_add,Nat.mul_assoc]
    obtain ⟨k,h⟩ := lowest (y := value (w 0)) (by rw [ht]; unfold d; omega)
    have mark : Marker (k+d*m) (value (w d)) := by rw [form]; exact zeros h _
    have size := Marker.height (x := value (w d)) (l := 0) (k := k+d*m) (by simpa)
    have le : d ≤ d*m := Nat.le_mul_of_pos_right _ pos
    have := node_marker (nodes d) (d := d-(k+1)) mark (by rw [ht] at *; omega)
    unfold d at *
    omega
  · have copies (i) : Copies m b i (value (w i)) := by
      induction i with
      | zero => trivial
      | succ i ih =>
        rw [Copies,repeatBlock,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,
          Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt small,Nat.zero_add]
        exact ⟨rfl,ih⟩
    have h := node_blocks (nodes (d+m)) (k := d+m)
      ⟨b,zero,by simpa using copies (d+m)⟩ pos triple (ht (d+m))
    omega

/-- Start anywhere on the branch, so this excludes eventual periodicity. -/
theorem no_period (w : Nat → Word) (nodes : ∀ i, Node (w i))
    (edge : ∀ i, up (w (i+1)) = 0::w i) {p : Nat} (pos : 0 < p)
    (repeats : ∀ i, digit (w (i+p+1)) = digit (w (i+1))) : False := by
  let m := p+p+p
  have digits (j i : Nat) : digit (w (j*m+i+1)) = digit (w (i+1)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul,show j*m+m+i = j*m+i+p+p+p by unfold m; omega,
        repeats,repeats,repeats,ih]
  have chunk (i : Nat) : ∃ b, b < 2^i ∧
      ∀ j, value (w (j*m+i)) = b + 2^i * value (w (j*m)) := by
    induction i with
    | zero => exact ⟨0,by decide,fun j => by simp⟩
    | succ i ih =>
      obtain ⟨b,small,h⟩ := ih
      have bit : digit (w (i+1)) < 2 := feed_bit 1494 _ 0 (by decide)
      refine ⟨2*b+digit (w (i+1)),by rw [Nat.pow_succ']; omega,fun j => ?_⟩
      rw [← Nat.add_assoc,append_digit (edge _),h,digits,Nat.pow_succ',
        Nat.mul_assoc,Nat.mul_add]
      omega
  have len (i) : (w i).length = i + (w 0).length := by
    induction i with
    | zero => simp
    | succ i ih => rw [length_step (edge i),ih]; omega
  obtain ⟨b,small,h⟩ := chunk m
  apply no_chunks (fun i => w (i*m)) (fun _ => nodes _) (by unfold m; omega)
    (by unfold m; omega) small
  · intro i
    simp only [Nat.zero_mul,len (i*m)]
  · intro i
    rw [Nat.succ_mul,h]

/-- On an infinite path where each mode determines its predecessor,
a pair of equal modes must recur at a fixed distance forever. -/
private theorem periodic {q : Nat} (f : Nat → Fin q)
    (back : ∀ i j, f (i+1) = f (j+1) → f i = f j) :
    ∃ p, 0 < p ∧ ∀ i, f (i+p) = f i := by
  apply Classical.byContradiction
  intro no
  have veto (k : Nat) : ∃ t, ∀ i ≥ t, ∀ p, 0 < p → p ≤ k → f (i+p) ≠ f i := by
    induction k with
    | zero => exact ⟨0,fun i _ p _ _ => by omega⟩
    | succ k ih =>
      obtain ⟨t,h⟩ := ih
      obtain ⟨j,diff⟩ := Classical.not_forall.mp
        (show ¬ ∀ i, f (i+(k+1)) = f i from fun same => no ⟨k+1,by omega,same⟩)
      refine ⟨t+j,fun i hi p hp le => ?_⟩
      by_cases small : p ≤ k
      · exact h i (by omega) p hp small
      have persists (l : Nat) : f (j+l+(k+1)) ≠ f (j+l) := by
        induction l with
        | zero => exact diff
        | succ l ih =>
          rw [show j+(l+1)+(k+1) = j+l+(k+1)+1 by omega]
          exact fun e => ih (back _ _ e)
      have := persists (i-j)
      rwa [Nat.add_sub_of_le (by omega : j ≤ i),show k+1 = p by omega] at this
  obtain ⟨t,h⟩ := veto q
  obtain ⟨i,j,lt,le,e⟩ := pigeon q (fun i => (f (t+i)).val) (fun _ _ => Fin.isLt _)
  apply h (t+i) (by omega) (j-i) (by omega) (by omega)
  rw [show t+i+(j-i) = t+j by omega]
  exact Fin.ext e.symm

/-- No finite labels on a branch can determine both the parent's label
and the new low bit. This applies even if the labels are assigned with
knowledge of the entire branch and only after an arbitrary starting depth. -/
theorem no_modes (w : Nat → Word) (nodes : ∀ i, Node (w i))
    (edge : ∀ i, up (w (i+1)) = 0::w i) {q : Nat} (f : Nat → Fin q)
    (determines : ∀ i j, f (i+1) = f (j+1) →
      f i = f j ∧ digit (w (i+1)) = digit (w (j+1))) : False := by
  obtain ⟨p,hp,eq⟩ := periodic f (fun i j e => (determines i j e).1)
  apply no_period w nodes edge hp
  intro i
  exact (determines (i+p) i (by rw [show i+p+1 = i+1+p by omega,eq])).2

end SmallMachine1494Branch
