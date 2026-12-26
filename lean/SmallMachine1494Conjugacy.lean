import SmallMachine1494BlockCode
import SmallMachine1494TwoSided
import SmallMachine1494FirstReset
import SmallMachine1494WindowCost
import SmallMachine1494Primitive

/-!
# 1494: mutually conjugate but disjoint row shifts

Assume a uniformly recurrent solution of the infinite decoder. The
unshifted decoder maps each row to the next with a leading zero. That
extra zero does not change the orbit closure. An output zero determines
the inverse scanner state and two input zeros determine the forward
scanner state. On the two row languages the waits are bounded separately.

Finite-window conjugacies exist for every pair. Their anticipation
cannot be uniformly bounded when returning to a fixed row.
-/

namespace SmallMachine1494Conjugacy
open SmallMachineSlow SmallMachine1494Loop SmallMachine1494Stream
open SmallMachine1494Separation SmallMachine1494Recurrent SmallMachine1494BlockCode

abbrev Step := State → Bit → State

/-- The forward scanner on a known input bit. -/
def scanStep (q : State) (b : Bit) : State := phase q (undo q b)

theorem actual : ∀ q b, scanStep q b = next 1494 q b := by decide +kernel

theorem reset : ∀ q, scanStep (scanStep q 0) 0 = 0 := by decide +kernel

private theorem flip : ∀ q b, undo q (undo q b) = b := by decide +kernel

/-- Read the r symbols strictly to the right, starting at the far end.
State A there is a placeholder. A reset inside the window makes its
choice irrelevant. -/
def read (step : Step) (u : Sequence) (a : Nat) : Nat → State
  | 0 => 0
  | r+1 => step (read step u (a+1) r) (u (a+1))

private theorem read_eq (step : Step) {u v : Sequence} {a b r : Nat}
    (m : Match u v a b (r+1)) : read step u a r = read step v b r := by
  induction r generalizing a b with
  | zero => rfl
  | succ r ih =>
    have e : Match u v (a+1) (b+1) (r+1) := by
      intro i hi
      rw [Nat.add_assoc,Nat.add_assoc]
      exact m _ (by omega)
    rw [read,read,ih e,m 1 (by omega)]

def recode (step : Step) (r : Nat) : Code where
  run u a := undo (read step u a r) (u a)
  delay := r
  agree e := by rw [read_eq step e]; exact congrArg (undo _) (e 0 (by omega))

/-- A two-letter reset starting at a+1+d suffices. The rightmost
letter is read first. A single zero also fits this form for phase. -/
private theorem correct (step : Step) (u : Sequence) (p : Nat → State)
    (edge : ∀ n, step (p (n+1)) (u (n+1)) = p n)
    (a d r : Nat) (le : d+2 ≤ r)
    (sync : ∀ t, step (step t (u (a+1+d+1))) (u (a+1+d)) = 0) :
    read step u a r = p a := by
  induction d generalizing a r with
  | zero =>
    obtain ⟨k,rfl⟩ : ∃ k, r = k+1+1 := ⟨r-2,by omega⟩
    rw [read,read,← edge a,← edge (a+1),sync,sync]
  | succ d ih =>
    cases r with
    | zero => omega
    | succ r =>
      have e := ih (a+1) r (by omega) (by
        rwa [show a+1+1+d = a+1+(d+1) by omega])
      rw [read,e,edge]

variable {x : Rows} {q : Labels}

/-- Every positive row supplies an actual 00. The first one needs
a finite argument, since recurrence there supplies only one zero. -/
theorem double_zero (s : Stream x q) (h : Uniform (x 0)) (j : Nat) :
    ∃ a, x (j+1) a = 0 ∧ x (j+1) (a+1) = 0 := by
  cases j with
  | zero => exact SmallMachine1494FirstReset.pair s
  | succ j =>
    obtain ⟨k,_,e⟩ := zeros s h.recurrent (j+1+1) 0
    exact ⟨k,e 0 (by omega),e 1 (by omega)⟩

/-- The waits for a reset are finite, but depend on the particular row. -/
theorem recover_rows (s : Stream x q) (h : Uniform (x 0)) (j : Nat) :
    ∃ r t, (recode phase r).run (x j) = enter x j ∧
      (recode scanStep t).run (enter x j) = x j := by
  obtain ⟨d,z⟩ := s.reset j 0
  obtain ⟨r,rep⟩ := uniform_rows s h j (0+d+1) 1
  obtain ⟨a,z₀,z₁⟩ := double_zero s h j
  obtain ⟨t,pair⟩ := uniform_rows s h (j+1) a 2
  refine ⟨r+2,t+2,?_,?_⟩
  · funext n
    obtain ⟨k,le,e⟩ := rep (n+1)
    have zero : x j (n+1+k) = 0 := (e 0 (by decide)).symm.trans z
    have p := correct phase (x j) (q j) (s.previous j) n k (r+2) (by omega)
      (fun _ => by rw [zero]; rfl)
    exact (congrArg (fun u => undo u (x j n)) p).trans (s.input j n)
  · have eq (n) : undo (q j n) (enter x j n) = x j n := by rw [← s.input,flip]
    have edge (n) : scanStep (q j (n+1)) (enter x j (n+1)) = q j n := by
      rw [scanStep,eq,s.previous]
    funext n
    obtain ⟨k,le,e⟩ := pair n
    have zero : enter x j (n+1+k) = 0 := by
      rw [show n+1+k = n+k+1 by omega,enter]
      exact (e 0 (by decide)).symm.trans z₀
    have zero' : enter x j (n+1+k+1) = 0 := by
      rw [show n+1+k = n+k+1 by omega,enter]
      exact (e 1 (by decide)).symm.trans z₁
    have p := correct scanStep (enter x j) (q j) edge n k (t+2) (by omega)
      (fun _ => by rw [zero,zero']; exact reset _)
    exact (congrArg (fun u => undo u (enter x j n)) p).trans (eq n)

/-- The unshifted decoder, with the leading zero retained, induces
the conjugacy. Returning prefixes ensure that zero contributes no
extra blocks to the orbit closure. -/
theorem adjacent (s : Stream x q) (h : Uniform (x 0)) (j : Nat) :
    ∃ r t, Between (x j) (x (j+1)) (recode phase r) (recode scanStep t) := by
  obtain ⟨r,t,f,g⟩ := recover_rows s h j
  have rep := (recode phase r).returns (uniform_rows s h j).recurrent
  rw [f] at rep
  have e : shift (enter x j) = x (j+1) := rfl
  refine ⟨r,t,(on_generators f g).change ?_ ?_⟩
  · rw [← e]; exact return_shift rep
  · rw [← e]; exact shift_in _

theorem conjugate (s : Stream x q) (h : Uniform (x 0)) (i j : Nat) :
    Conjugate (x i) (x j) := by
  have fromRoot (n) : Conjugate (x 0) (x n) := by
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      obtain ⟨r,t,b⟩ := adjacent s h n
      exact ih.trans ⟨_,_,b⟩
  exact (fromRoot i).symm.trans (fromRoot j)

/-- The same systems up to finite-window recoding, with disjoint sets
of points even after taking orbit closures. -/
theorem disjoint_conjugate (s : Stream x q) (h : Uniform (x 0)) {i j : Nat} (lt : i < j) :
    Conjugate (x i) (x j) ∧ ¬ ∃ z, Included z (x i) ∧ Included z (x j) := by
  refine ⟨conjugate s h i j,?_⟩
  rintro ⟨z,u,v⟩
  obtain ⟨m,sep⟩ := separated s h lt
  obtain ⟨a,e⟩ := u 0 m
  obtain ⟨b,d⟩ := v 0 m
  exact sep b a fun k hk => (d k hk).symm.trans (e k hk)

/-- Recoding back to a fixed presentation requires growing windows.
This applies even when the code need not be invertible. -/
theorem cost (s : Stream x q) (h : Uniform (x 0)) (i : Nat) :
    ∃ K, ∀ (j : Nat) (f : Code), Included (f.run (x j)) (x i) → j ≤ f.delay + K := by
  obtain ⟨K,b⟩ := SmallMachine1494WindowCost.lower s h i
  exact ⟨K,fun j f h' => b j f.delay _ h' (fun _ _ e => f.agree e)⟩

open SmallMachine1494TwoSided (InShift Bi cut Inverses)

/-- In the two-sided convention the same codes work. Both spaces are
nonempty and even their sets of right rays are disjoint. -/
theorem two_sided (s : Stream x q) (h : Uniform (x 0)) {i j : Nat} (lt : i < j) :
    (∃ u, InShift u (x i)) ∧ (∃ v, InShift v (x j)) ∧
    (∃ f g, Inverses (x i) (x j) f g) ∧
    ¬ ∃ u v, InShift u (x i) ∧ InShift v (x j) ∧ cut u 0 = cut v 0 := by
  obtain ⟨u,a,_⟩ := SmallMachine1494TwoSided.extension (uniform_rows s h i).recurrent
  obtain ⟨v,b,_⟩ := SmallMachine1494TwoSided.extension (uniform_rows s h j).recurrent
  obtain ⟨c,d⟩ := disjoint_conjugate s h lt
  refine ⟨⟨u,a⟩,⟨v,b⟩,SmallMachine1494TwoSided.conjugate c,?_⟩
  rintro ⟨l,r,p,t,e⟩
  exact d ⟨_,p 0,e.symm ▸ t 0⟩

/-- A general two-sided rule may use m bits to the left and r to the
right. Test it on an extension of the generating point at offset m. -/
theorem two_sided_cost (s : Stream x q) (h : Uniform (x 0)) (i : Nat) :
    ∃ K, ∀ (j m r : Nat) (F : Bi → Bi),
      (∀ u, InShift u (x j) → InShift (F u) (x i)) →
      (∀ u, InShift u (x j) → ∀ a b : Int,
        (∀ n : Nat, n ≤ m+r → u (a-m+n) = u (b-m+n)) → F u a = F u b) →
      j ≤ m+r+K := by
  obtain ⟨K,lower⟩ := SmallMachine1494WindowCost.lower s h i
  refine ⟨K,fun j m r F into rule => ?_⟩
  obtain ⟨u,mem,e⟩ := SmallMachine1494TwoSided.extension (uniform_rows s h j).recurrent
  apply lower j (m+r) _ (into u mem m)
  intro a b eq
  apply rule u mem
  intro n le
  rw [show (m : Int)+a-m+n = 0+↑(a+n) by omega,show (m : Int)+b-m+n = 0+↑(b+n) by omega]
  change cut u 0 (a+n) = cut u 0 (b+n)
  rw [e]
  exact eq n (by omega)

/-- Specialize to either coding convention for a primitive substitution. -/
theorem generated {p : Nat} {f : Fin p → List (Fin p)} {a : Fin p}
    {c : Fin p → Bit} {z : Sequence} (s : Stream x q)
    (g : SmallMachine1494Primitive.Generated f z a c)
    (conv : x 0 = z ∨ x 0 = (fun i => z (1+i))) {i j : Nat} (lt : i < j) :
    Conjugate (x i) (x j) ∧ ¬ ∃ y, Included y (x i) ∧ Included y (x j) := by
  apply disjoint_conjugate s _ lt
  cases conv with
  | inl e => rw [e]; exact SmallMachine1494Primitive.uniform g
  | inr e => rw [e]; exact SmallMachine1494Primitive.tail (SmallMachine1494Primitive.uniform g)

end SmallMachine1494Conjugacy
