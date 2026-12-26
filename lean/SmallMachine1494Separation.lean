import SmallMachine1494Recurrent

/-!
# Different decoded rows cannot keep sharing blocks

For a recurrent outer stream of bounded zero runs, the block language of
a later row cannot be contained in that of any earlier row. For uniformly
recurrent outer streams each pair of rows has a finite bound on the lengths
of common blocks, even allowing the two blocks to start at unrelated offsets.
-/

namespace SmallMachine1494Separation
open SmallMachineSlow SmallMachine1494Loop SmallMachine1494Stream
open SmallMachine1494Recurrent

/-- Agreement of two blocks of length n at arbitrary offsets a and b. -/
def Match (u v : Sequence) (a b n : Nat) : Prop :=
  ∀ m < n, u (a+m) = v (b+m)

/-- Every finite block of u occurs in v. -/
def Included (u v : Sequence) : Prop := ∀ a n, ∃ b, Match u v a b n

/-- Every finite block occurs with bounded gaps, depending on the block. -/
def Uniform (u : Sequence) : Prop :=
  ∀ a n, ∃ r, ∀ t, ∃ k ≤ r, Match u u a (t+k) n

/-- No run of k consecutive zeros starts anywhere in u. -/
def Gap (u : Sequence) (k : Nat) : Prop :=
  ∀ a, ¬ ∀ i < k, u (a+i) = 0

variable {x : Rows} {q : Labels} {u v w : Sequence}

theorem Uniform.recurrent (h : Uniform u) : Recurrent u := by
  intro m t
  obtain ⟨_,a⟩ := h 0 m
  obtain ⟨k,_,e⟩ := a t
  exact ⟨t+k,by omega,fun i hi => by simpa using (e i hi).symm⟩

theorem Included.trans (a : Included u v) (b : Included v w) : Included u w := by
  intro p n
  obtain ⟨t,l⟩ := a p n
  obtain ⟨r,h⟩ := b t n
  exact ⟨r,fun i hi => (l i hi).trans (h i hi)⟩

/-- Three consecutive zero inputs give a zero output at the earliest
index. In this coordinate system the scanner reads from right to left. -/
private theorem three (s : Stream x q) (j n : Nat)
    (a : x (j+1) n = 0) (b : x (j+1) (n+1) = 0) (c : x (j+1) (n+2) = 0) :
    x j (n+1) = 0 := by
  have z (i : Nat) (e : x (j+1) i = 0) :
      undo (q j (i+1)) (x j (i+1)) = 0 := (s.input j (i+1)).trans e
  have back : ∀ (r : State) (a b c : Bit),
      undo r c = 0 → undo (phase r c) b = 0 →
      undo (phase (phase r c) b) a = 0 → a = 0 := by decide +kernel
  have p := s.previous j (n+2)
  have r := s.previous j (n+1)
  apply back (q j (n+3)) _ (x j (n+2)) (x j (n+3)) (z _ c)
  · rw [p]; exact z _ b
  · rw [p,r]; exact z _ a

theorem gap_step (s : Stream x q) {j k : Nat} (g : Gap (x j) k) :
    Gap (x (j+1)) (k+2) := by
  intro a h
  apply g (a+1)
  intro i hi
  rw [show a+1+i = a+i+1 by omega]
  apply three s
  · exact h i (by omega)
  · rw [Nat.add_assoc]; exact h _ (by omega)
  · rw [Nat.add_assoc]; exact h _ (by omega)

theorem gap_bound (s : Stream x q) {k : Nat} (g : Gap (x 0) k) (j : Nat) :
    Gap (x j) (k+2*j) := by
  induction j with
  | zero => exact g
  | succ j ih =>
    rw [show k+2*(j+1) = k+2*j+2 by omega]
    exact gap_step s ih

/-- A shared zero fixes both phases independently of still later bits. -/
private theorem synchronize (s : Stream x q) (i j a b d : Nat)
    (z : x i (a+d+1) = 0)
    (eq : ∀ m ≤ d, x i (a+m+1) = x j (b+m+1)) : q i a = q j b := by
  induction d generalizing a b with
  | zero =>
    rw [← s.previous i a,← s.previous j b,← eq 0 (by omega),z]
    rfl
  | succ d ih =>
    have prev := ih (a+1) (b+1) (by rwa [show a+1+d+1 = a+(d+1)+1 by omega])
      (fun m le => by
        rw [show a+1+m+1 = a+(m+1)+1 by omega, show b+1+m+1 = b+(m+1)+1 by omega]
        exact eq _ (by omega))
    rw [← s.previous i a,← s.previous j b,prev,eq 0 (by omega)]

/-- A prescribed finite block of the next row can be reproduced from
one sufficiently long block of this row. The same length works for
copies starting anywhere in any row. -/
theorem locality (s : Stream x q) (i a n : Nat) :
    ∃ l, ∀ j b, Match (x i) (x j) a b l → Match (x (i+1)) (x (j+1)) a b n := by
  obtain ⟨d,z⟩ := s.reset i (a+n)
  refine ⟨n+d+2, fun j b eq m lt => ?_⟩
  have p := synchronize s i j (a+m+1) (b+m+1) (n+d-(m+1))
    (by rwa [show a+m+1+(n+d-(m+1))+1 = a+n+d+1 by omega]) (by
      intro t ht
      rw [show a+m+1+t+1 = a+(m+1+t+1) by omega,
        show b+m+1+t+1 = b+(m+1+t+1) by omega]
      exact eq _ (by omega))
  change enter x i (a+m+1) = enter x j (b+m+1)
  rw [← s.input,← s.input,p,Nat.add_assoc a,Nat.add_assoc b,eq _ (by omega)]

theorem uniform_rows (s : Stream x q) (h : Uniform (x 0)) (i : Nat) :
    Uniform (x i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    intro a n
    obtain ⟨l,f⟩ := locality s i a n
    obtain ⟨r,hr⟩ := ih a l
    refine ⟨r,fun t => ?_⟩
    obtain ⟨k,le,e⟩ := hr t
    exact ⟨k,le,f _ _ e⟩

theorem propagate (s : Stream x q) {i j : Nat} (h : Included (x i) (x j)) (n : Nat) :
    Included (x (i+n)) (x (j+n)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro a m
    obtain ⟨l,f⟩ := locality s (i+n) a m
    obtain ⟨b,e⟩ := ih a l
    exact ⟨b,f _ _ e⟩

/-- Inclusion would propagate indefinitely, eventually copying an
impossibly long zero block into the fixed earlier row. -/
theorem no_inclusion (s : Stream x q) (r : Recurrent (x 0)) {k : Nat}
    (g : Gap (x 0) k) {i j : Nat} (lt : i < j) : ¬ Included (x j) (x i) := by
  intro h
  let d := j-i
  have pos : 0 < d := by omega
  have chain (n : Nat) : Included (x (i+n*d)) (x i) := by
    induction n with
    | zero =>
      rw [Nat.zero_mul,Nat.add_zero]
      exact fun a _ => ⟨a,fun _ _ => rfl⟩
    | succ n ih =>
      rw [Nat.succ_mul,show i+(n*d+d) = j+n*d by unfold d; omega]
      exact (propagate s h (n*d)).trans ih
  let m := k+2*i
  have big : m ≤ i+m*d := Nat.le_trans (Nat.le_mul_of_pos_right _ pos) (by omega)
  obtain ⟨a,_,z⟩ := zeros s r (i+m*d) 0
  obtain ⟨b,e⟩ := chain m a m
  exact gap_bound s g i b (fun p hp => (e p hp).symm.trans (z _ (Nat.lt_of_lt_of_le hp big)))

/-- For a uniformly recurrent outer stream, *each pair* of distinct
rows has a finite upper bound on the length of any common block. -/
theorem separated (s : Stream x q) (h : Uniform (x 0)) {i j : Nat} (lt : i < j) :
    ∃ m, ∀ a b, ¬ Match (x j) (x i) a b m := by
  obtain ⟨r,hr⟩ := h 0 1
  have g : Gap (x 0) (r+1) := by
    intro a z
    obtain ⟨k,le,eq⟩ := hr a
    have zero : x 0 0 = 0 := (eq 0 (by decide)).trans (z k (by omega))
    have bad := s.input 0 0
    rw [s.root,zero] at bad
    exact (by decide +kernel : undo 1 0 ≠ 0) bad
  apply Classical.byContradiction
  intro fail
  apply no_inclusion s h.recurrent g lt
  intro a n
  obtain ⟨l,rep⟩ := uniform_rows s h j a n
  have common : ∃ t b, Match (x j) (x i) t b (l+n) := by
    apply Classical.byContradiction
    exact fun bad => fail ⟨l+n,fun t b e => bad ⟨t,b,e⟩⟩
  obtain ⟨t,b,e⟩ := common
  obtain ⟨k,le,f⟩ := rep t
  refine ⟨b+k,fun m hm => (f m hm).trans ?_⟩
  rw [Nat.add_assoc,Nat.add_assoc]
  exact e _ (by omega)

end SmallMachine1494Separation
