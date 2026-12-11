import Std

/-!
# Finite proof search and a syntactic Rosser reduction

A proof system acts on a type of sentence codes. `P.Provable s` means that
some natural number passes the proof checker for the code `s`. Syntactic
equivalence in that system is distinct from agreement in the standard model.

The search `P.bad R p` inspects only proof numbers through p. The Rosser
argument below requires consistency, elementary internal facts about proof
verification and order, and a diagonal sentence. Independence is derived.

This file does not implement PA syntax or a PA proof verifier. To specialize
the result to PA one needs those objects, the arithmetic and fixed-point
instances, and an internal proof that the machine sentence is equivalent
to the Rosser sentence. A Lean equivalence for the natural-number dynamics
alone does not supply that last proof.
-/

namespace CollatzRosser

/-- Sentence codes with a Boolean proof checker. -/
structure System (S : Type) where
  proof : Nat → S → Bool
  neg : S → S
  imp : S → S → S

variable {S : Type}

namespace System

def Provable (P : System S) (s : S) : Prop := ∃ n, P.proof n s = true

def Consistent (P : System S) : Prop :=
  ∀ s, P.Provable s → P.Provable (P.neg s) → False

def Independent (P : System S) (s : S) : Prop :=
  ¬ P.Provable s ∧ ¬ P.Provable (P.neg s)

/-- Both implications must have actual proof codes in the object system. -/
def Equiv (P : System S) (s t : S) : Prop :=
  P.Provable (P.imp s t) ∧ P.Provable (P.imp t s)

/-- Detect a proof of R with no proof of its negation at an earlier or
equal number. Ties go to the proof of the negation. -/
def bad (P : System S) (R : S) (p : Nat) : Bool :=
  P.proof p R && !((List.range (p+1)).any (fun q => P.proof q (P.neg R)))

theorem bad_iff (P : System S) (R : S) (p : Nat) :
    P.bad R p = true ↔ P.proof p R = true ∧ ∀ q ≤ p, P.proof q (P.neg R) = false := by
  simp only [bad, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    List.mem_range, Nat.lt_succ_iff, Bool.not_eq_true]

theorem clear_iff (P : System S) (R : S) :
    (∀ p, P.bad R p = false) ↔
    ∀ p, P.proof p R = true → ∃ q ≤ p, P.proof q (P.neg R) = true := by
  constructor
  · intro clear p hp
    have any := clear p
    simp [bad, hp, List.any_eq_true, Nat.lt_succ_iff] at any
    exact any
  · intro comparison p
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨hp, earlier⟩ := (bad_iff P R p).mp hit
    obtain ⟨q, le, proof⟩ := comparison p hp
    exact Bool.eq_false_iff.mp (earlier q le) proof

end System

/-- Internal sentence constructors and provability facts for *arbitrary*
sentences s,t. In the intended arithmetic interpretation,

* `checks p s` says that p proves s,
* `absent n s` says that no proof of s has number below n,
* `cover s t` says every proof of s has a proof of t at a number no larger.

For `splitAt`, divide the possible proof numbers p of s at q. The case
p < q is excluded by `absent q s`. In the other case q itself witnesses
the required proof of t. Each application only uses a fixed numeral q. -/
structure Arithmetic (P : System S) where
  checks : Nat → S → S
  absent : Nat → S → S
  cover : S → S → S
  mp : ∀ {s t}, P.Provable (P.imp s t) → P.Provable s → P.Provable t
  contra : ∀ {s t}, P.Provable (P.imp s t) → P.Provable (P.imp (P.neg t) (P.neg s))
  accepts : ∀ p s, P.proof p s = true → P.Provable (checks p s)
  rejects : ∀ p s, P.proof p s = false → P.Provable (P.neg (checks p s))
  empty : ∀ s, P.Provable (absent 0 s)
  extend : ∀ n s, P.Provable (P.imp (absent n s)
    (P.imp (P.neg (checks n s)) (absent (n+1) s)))
  specialize : ∀ p s t, P.Provable (P.imp (cover s t)
    (P.imp (checks p s) (P.neg (absent (p+1) t))))
  splitAt : ∀ q s t, P.Provable (P.imp (checks q t)
    (P.imp (absent q s) (cover s t)))

/-- An internal fixed point of the comparison formula. -/
structure RosserData (P : System S) (R : S) where
  arith : Arithmetic P
  fixed : P.Equiv R (arith.cover R (P.neg R))

/-- Finite verification. A separate internal proof exists for each
standard numeral n. There is no rule of inference over all numerals. -/
theorem absent_provable (P : System S) (A : Arithmetic P) (s : S) (n : Nat)
    (none : ∀ i < n, P.proof i s = false) : P.Provable (A.absent n s) := by
  induction n with
  | zero => exact A.empty s
  | succ n ih =>
    have first := ih (fun i hi => none i (Nat.lt_succ_of_lt hi))
    have last := A.rejects n s (none n (Nat.lt_succ_self _))
    exact A.mp (A.mp (A.extend n s) first) last

/-- If R had a proof p, consistency would rule out all smaller or
equal proofs of its negation. The fixed point would then contradict
that finite fact inside the system. -/
theorem unprovable (P : System S) (R : S) (cons : P.Consistent)
    (data : RosserData P R) : ¬ P.Provable R := by
  intro proved
  obtain ⟨p, hp⟩ := proved
  let A := data.arith
  have closed := A.mp data.fixed.1 ⟨p, hp⟩
  have forbidden := A.mp (A.mp (A.specialize p R (P.neg R)) closed) (A.accepts p R hp)
  have none := absent_provable P A (P.neg R) (p+1) (fun q _ =>
    Bool.eq_false_iff.mpr (fun hq => cons R ⟨p, hp⟩ ⟨q, hq⟩))
  exact cons _ none forbidden

/-- If the negation had a proof q, verification below q and the witness
q above that cut would give an internal proof of R. -/
theorem unrefutable (P : System S) (R : S) (cons : P.Consistent)
    (data : RosserData P R) : ¬ P.Provable (P.neg R) := by
  rintro ⟨q, hq⟩
  let A := data.arith
  have none := absent_provable P A R q (fun p _ =>
    Bool.eq_false_iff.mpr (fun hp => cons R ⟨p, hp⟩ ⟨q, hq⟩))
  have witness := A.accepts q (P.neg R) hq
  have closed := A.mp (A.mp (A.splitAt q R (P.neg R)) witness) none
  exact cons R (A.mp data.fixed.2 closed) ⟨q, hq⟩

theorem no_bad (P : System S) (R : S) (cons : P.Consistent)
    (data : RosserData P R) : ∀ p, P.bad R p = false := by
  intro p
  exact Bool.eq_false_iff.mpr (fun hit =>
    unprovable P R cons data ⟨p, ((P.bad_iff R p).mp hit).1⟩)

/-- Syntactic equivalence preserves independence. -/
theorem transfer (P : System S) (A : Arithmetic P) (s t : S) (indep : P.Independent s)
    (link : P.Equiv t s) : P.Independent t :=
  ⟨fun proof => indep.1 (A.mp link.1 proof),
   fun proof => indep.2 (A.mp (A.contra link.2) proof)⟩

/-- Transfer the two unprovability results along internally proved
implications between the machine sentence M and the fixed point R. -/
theorem independent (P : System S) (R M : S) (cons : P.Consistent)
    (data : RosserData P R) (link : P.Equiv M R) : P.Independent M :=
  transfer P data.arith R M ⟨unprovable P R cons data, unrefutable P R cons data⟩ link

/-- The machine arithmetization may directly use the no-bad-proof formula
without mentioning the auxiliary fixed point in its proof of equivalence. -/
theorem independent_of_cover (P : System S) (R M : S) (cons : P.Consistent)
    (data : RosserData P R) (link : P.Equiv M (data.arith.cover R (P.neg R))) :
    P.Independent M :=
  transfer P data.arith _ M
    (independent P R _ cons data ⟨data.fixed.2, data.fixed.1⟩) link

end CollatzRosser
