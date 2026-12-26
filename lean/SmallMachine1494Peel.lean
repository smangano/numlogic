import SmallMachine1494Conjugacy

/-!
# The one-sided boundary matters

Keeping the leading bit gives a conjugacy. Dropping it gives a map
that identifies two points of the orbit closure. The second fact is
the standard one-sided shift obstruction (cf. Coven and Keane,
arXiv:math/0608257, p. 1). We give the binary finite-block proof.
-/

namespace SmallMachine1494Peel
open SmallMachineSlow SmallMachine1494Loop SmallMachine1494Stream
open SmallMachine1494Separation SmallMachine1494BlockCode SmallMachine1494Conjugacy

variable {x : Rows} {q : Labels} {u v : Sequence}

noncomputable def decode (z : Sequence) : Sequence :=
  fun i => undo (stateAt z i) (z i)

private theorem read_phase (z : Sequence) (i r : Nat) :
    read phase z i r = readBack z i r := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => rw [SmallMachine1494Conjugacy.read,readBack,ih]

private theorem agree (e : Match u v a b (d+2)) (zero : v (b+d+1) = 0) :
    decode u a = decode v b := by
  have z : u (a+d+1) = 0 := by
    rw [Nat.add_assoc,e _ (by omega),← Nat.add_assoc,zero]
  unfold decode
  rw [stateAt_eq z,stateAt_eq zero,← read_phase,← read_phase]
  exact (recode phase (d+1)).agree e

/-- The code from the conjugacy proof coincides with the original
decoder before the shift, on all points of the source orbit closure. -/
theorem on_closure (s : Stream x q) (h : Uniform (x 0)) (j : Nat) :
    ∃ f g, Between (x j) (x (j+1)) f g ∧
      ∀ z, Included z (x j) → f.run z = decode z ∧ peel z = shift (f.run z) := by
  obtain ⟨r,t,f,g⟩ := recover_rows s h j
  let F := recode phase r
  have rep := F.returns (uniform_rows s h j).recurrent
  change F.run (x j) = _ at f
  rw [f] at rep
  refine ⟨F,recode scanStep t,(on_generators f g).change
    (return_shift rep) (shift_in (enter x j)),fun z inc => ?_⟩
  suffices eq : F.run z = decode z from ⟨eq,by rw [eq]; rfl⟩
  funext a
  obtain ⟨p,zp⟩ := s.reset j 0
  obtain ⟨R,wait⟩ := uniform_rows s h j (0+p+1) 1
  obtain ⟨b,e⟩ := inc a (R+2+F.delay)
  obtain ⟨d,le,m⟩ := wait (b+1)
  have zero : x j (b+d+1) = 0 := by
    rw [show b+d+1 = b+1+d by omega]
    exact (m 0 (by decide)).symm.trans zp
  have copy := agree (u := z) (a := a) (fun i hi => e i (by omega)) zero
  rw [copy,F.agree (v := x j) (b := b) (fun i hi => e i (by omega)),f,
      decode,s.state,s.input]

/-- Encode a finite window for the earlier no-label theorem. -/
private def tag (z : Sequence) (a : Nat) : (n : Nat) → Fin (2^n)
  | 0 => ⟨0,by decide⟩
  | n+1 => ⟨(z a).val + 2*(tag z (a+1) n).val,by
      have := (tag z (a+1) n).isLt
      have := (z a).isLt
      rw [Nat.pow_succ]; omega⟩

private theorem tag_eq {a b n : Nat} :
    tag u a n = tag u b n ↔ Match u u a b n := by
  induction n generalizing a b with
  | zero => exact ⟨fun _ i hi => by omega,fun _ => rfl⟩
  | succ n ih =>
    constructor
    · intro e i hi
      have h := congrArg Fin.val e
      simp only [tag] at h
      cases i with
      | zero => simp only [Nat.add_zero]; exact Fin.ext (by omega)
      | succ i =>
        rw [show a+(i+1) = a+1+i by omega,show b+(i+1) = b+1+i by omega]
        exact ih.mp (Fin.ext (by omega)) i (by omega)
    · intro m
      have t : Match u u (a+1) (b+1) n := by
        intro i hi
        rw [Nat.add_assoc,Nat.add_assoc]
        exact m _ (by omega)
      have eq : u a = u b := m 0 (by omega)
      simp only [tag,ih.mpr t,eq]

/-- Some length-n word occurs after both 0 and 1. Otherwise its
preceding symbol could be recovered with a bounded window. -/
private theorem forks (s : Stream x q) (j n : Nat) :
    ∃ a b, x j a = 0 ∧ x j b = 1 ∧ Match (x j) (x j) (a+1) (b+1) n := by
  apply Classical.byContradiction
  intro bad
  apply s.no_labels j 0 (fun i => tag (x j) (i+1) n)
  intro a b eq
  have m := tag_eq.mp eq
  have same : x j (a+1) = x j (b+1) := by
    have split : ∀ c d : Bit, c = d ∨ (c = 0 ∧ d = 1) ∨ (d = 0 ∧ c = 1) := by decide
    rcases split (x j (a+1)) (x j (b+1)) with e|⟨u,v⟩|⟨u,v⟩
    · exact e
    · exact (bad ⟨_,_,u,v,m⟩).elim
    · exact (bad ⟨_,_,u,v,fun i hi => (m i hi).symm⟩).elim
  refine ⟨tag_eq.mpr ?_,by simpa using same⟩
  intro i hi
  cases i with
  | zero => exact same
  | succ i =>
    rw [show a+1+(i+1) = a+1+1+i by omega,show b+1+(i+1) = b+1+1+i by omega]
    exact m i (by omega)

/-- Keep an unbounded set of indices while successively fixing bits. -/
private structure Pool where
  ok : Nat → Prop
  large : ∀ t, ∃ n ≥ t, ok n

private theorem select (p : Pool) (f : Nat → Bit) :
    ∃ b, ∀ t, ∃ n ≥ t, p.ok n ∧ f n = b := by
  by_cases h : ∀ t, ∃ n ≥ t, p.ok n ∧ f n = 0
  · exact ⟨0,h⟩
  obtain ⟨k,fail⟩ : ∃ k, ¬ ∃ n ≥ k, p.ok n ∧ f n = 0 := by
    apply Classical.byContradiction
    exact fun no => h fun k => Classical.byContradiction fun e => no ⟨k,e⟩
  refine ⟨1,fun t => ?_⟩
  obtain ⟨n,le,ok⟩ := p.large (t+k)
  have ne : f n ≠ 0 := fun e => fail ⟨n,by omega,ok,e⟩
  exact ⟨n,by omega,ok,(by decide : ∀ b : Bit, b ≠ 0 → b = 1) _ ne⟩

private noncomputable def pools (f : Nat → Sequence) : Nat → Pool
  | 0 => ⟨fun _ => True,fun t => ⟨t,by omega,trivial⟩⟩
  | n+1 =>
    let p := pools f n
    let e := select p (fun k => f k n)
    ⟨fun k => p.ok k ∧ f k n = Classical.choose e,Classical.choose_spec e⟩

private theorem diagonal (f : Nat → Sequence) :
    ∃ y : Sequence, ∀ k, ∃ n ≥ k, ∀ i < k, f n i = y i := by
  let y := fun i => Classical.choose (select (pools f i) (fun n => f n i))
  have fixed (k n) (h : (pools f k).ok n) : ∀ i < k, f n i = y i := by
    induction k with
    | zero => omega
    | succ k ih =>
      change (pools f k).ok n ∧ f n k = y k at h
      intro i hi
      by_cases e : i = k
      · subst i; exact h.2
      exact ih h.1 i (by omega)
  refine ⟨y,fun k => ?_⟩
  obtain ⟨n,le,h⟩ := (pools f k).large k
  exact ⟨n,le,fixed k n h⟩

private def cons (b : Bit) (y : Sequence) : Sequence
  | 0 => b
  | i+1 => y i

private theorem in_closure {b : Bit} {y : Sequence}
    (p : ∀ k, ∃ a, u a = b ∧ ∀ i < k, u (a+1+i) = y i) :
    Included (cons b y) u := by
  intro t n
  obtain ⟨a,e,h⟩ := p (t+n)
  refine ⟨a+t,fun i hi => ?_⟩
  rw [Nat.add_assoc a]
  cases eq : t+i with
  | zero => exact e.symm
  | succ m =>
    rw [show a+(m+1) = a+1+m by omega]
    exact (h m (by omega)).symm

/-- The orbit closure contains two distinct points with the same
infinite tail. There is no recurrence hypothesis for this fact. -/
theorem collision (s : Stream x q) (j : Nat) :
    ∃ u v, Included u (x j) ∧ Included v (x j) ∧ u ≠ v ∧ shift u = shift v := by
  let a := fun n => Classical.choose (forks s j n)
  let b := fun n => Classical.choose (Classical.choose_spec (forks s j n))
  have spec (n) : x j (a n) = 0 ∧ x j (b n) = 1 ∧
      Match (x j) (x j) (a n+1) (b n+1) n :=
    Classical.choose_spec (Classical.choose_spec (forks s j n))
  obtain ⟨y,sub⟩ := diagonal (fun n i => x j (a n+1+i))
  refine ⟨cons 0 y,cons 1 y,in_closure ?_,in_closure ?_,?_,rfl⟩
  · intro k
    obtain ⟨n,_,p⟩ := sub k
    exact ⟨a n,(spec n).1,p⟩
  · intro k
    obtain ⟨n,le,p⟩ := sub k
    exact ⟨b n,(spec n).2.1,fun i hi =>
      ((spec n).2.2 i (by omega)).symm.trans (p i hi)⟩
  · exact fun e => (by decide : (0 : Bit) ≠ 1) (congrFun e 0)

/-- The exact decoder from SmallMachine1494Stream, including deletion,
identifies the two points above. They need not both be admissible seeds. -/
theorem peel_collision (s : Stream x q) (h : Uniform (x 0)) (j : Nat) :
    ∃ u v, Included u (x j) ∧ Included v (x j) ∧ u ≠ v ∧ peel u = peel v := by
  obtain ⟨u,v,a,b,ne,e⟩ := collision s j
  obtain ⟨f,_,_,map⟩ := on_closure s h j
  refine ⟨u,v,a,b,ne,?_⟩
  rw [(map u a).2,(map v b).2,← f.commutes,← f.commutes,e]

end SmallMachine1494Peel
