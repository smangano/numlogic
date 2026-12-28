import SmallMachineSlow

/-!
# A certificate for a proposed one-tick graph

Given a reader, a guard and signed edge bounds, check coverage on canonical
words of *all* lengths. The producer may suggest cuts and credit bounds.
Only the initial, closure and terminal checks matter for soundness.
-/

namespace OELCoverage
open SmallMachineSlow

/-- Scan the canonical word low bit first. Zero has no bits. The final
state supplies both a label and a possible extra signed cost. -/
structure Reader (n : Nat) where
  root : Fin n
  step : Fin n → Bit → Fin n
  pay : Fin n → Bit → Int
  finish : Fin n → Int
  label : Fin n → Nat

variable {n : Nat}

def last (R : Reader n) (u : Fin n) (x : Nat) : Fin n :=
  if x = 0 then u else last R (R.step u (low x)) (x / 2)
termination_by x
decreasing_by omega

def height (R : Reader n) (u : Fin n) (x : Nat) : Int :=
  if x = 0 then R.finish u else R.pay u (low x) + height R (R.step u (low x)) (x / 2)
termination_by x
decreasing_by omega

/-- Missing edges are forbidden. A present edge is an upper bound on
output height minus input height. -/
abbrev Graph := Nat → Nat → Option Int

def Fits (edge : Option Int) (d : Int) : Prop :=
  edge.isSome = true ∧ d ≤ edge.getD 0

instance (edge : Option Int) (d : Int) : Decidable (Fits edge d) := by
  unfold Fits
  infer_instance

def Obligation (R : Reader n) (G : Fin n → Bool) (E : Graph)
    (u v : Fin n) (x y : Nat) (credit : Int) : Prop :=
  G (last R u x) = true →
  Fits (E (R.label (last R u x)) (R.label (last R v y)))
    (credit + height R v y - height R u x)

instance (R : Reader n) (G : Fin n → Bool) (E : Graph)
    (u v : Fin n) (x y : Nat) (d : Int) : Decidable (Obligation R G E u v x y d) := by
  unfold Obligation
  infer_instance

def Holds (c : Nat) (R : Reader n) (G : Fin n → Bool) (E : Graph) (x : Nat) : Prop :=
  Obligation R G E R.root R.root x (tick c x) 0

instance (c : Nat) (R : Reader n) (G : Fin n → Bool) (E : Graph) (x : Nat) :
    Decidable (Holds c R G E x) := by unfold Holds; infer_instance

def Covers (c : Nat) (R : Reader n) (G : Fin n → Bool) (E : Graph) : Prop :=
  ∀ x, Holds c R G E x

/-- At a cut, q is the scanner state and u,v are the reader states.
The flag predicts whether the *whole remaining output* is zero. -/
structure Key (n : Nat) where
  q : State
  u : Fin n
  v : Fin n
  empty : Bool
  deriving DecidableEq

/-- The integer bounds the difference in charges already incurred. -/
abbrev Row (n : Nat) := Key n × Int

def Admits (rows : List (Row n)) (k : Key n) (d : Int) : Prop :=
  ∃ r ∈ rows, r.1 = k ∧ d ≤ r.2

instance (rows : List (Row n)) (k : Key n) (d : Int) :
    Decidable (Admits rows k d) := by unfold Admits; infer_instance

/-- Pay for the first input bit and discard the scanner's first output bit. -/
def first (c : Nat) (R : Reader n) (b : Bit) (e : Bool) : Key n :=
  ⟨next c 0 b, R.step R.root b, R.root, e⟩

def Compatible (c : Nat) (k : Key n) (b : Bit) (e : Bool) : Prop :=
  k.empty = (decide (out c k.q b = 0) && e)

instance (c : Nat) (k : Key n) (b : Bit) (e : Bool) :
    Decidable (Compatible c k b e) := by unfold Compatible; infer_instance

/-- Freeze the output reader on padding. A zero *below* a higher one
is a real symbol and must still be read and charged. -/
def step (c : Nat) (R : Reader n) (k : Key n) (b : Bit) (e : Bool) : Key n :=
  ⟨next c k.q b, R.step k.u b,
    if k.empty then k.v else R.step k.v (low (out c k.q b)), e⟩

def delta (c : Nat) (R : Reader n) (k : Key n) (b : Bit) : Int :=
  (if k.empty then 0 else R.pay k.v (low (out c k.q b))) - R.pay k.u b

/-- The final input bit is always one. Consume its actual output with
the flush, trimming only the high zeros. -/
def Terminal (c : Nat) (R : Reader n) (G : Fin n → Bool) (E : Graph) (r : Row n) : Prop :=
  r.1.empty = decide (scan c r.1.q 1 = 0) →
  Obligation R G E r.1.u r.1.v 1 (scan c r.1.q 1) r.2

instance (c : Nat) (R : Reader n) (G : Fin n → Bool) (E : Graph) (r : Row n) :
    Decidable (Terminal c R G E r) := by unfold Terminal; infer_instance

/-- A concrete input witnesses a nonempty guard. Lengths zero and one
have no internal cuts. For all longer words check both guesses after
the dropped bit and every consistent continuation. -/
def Checked (c : Nat) (R : Reader n) (G : Fin n → Bool) (E : Graph)
    (rows : List (Row n)) (w : Nat) : Prop :=
  Flushes c ∧ G (last R R.root w) = true ∧ Holds c R G E 0 ∧ Holds c R G E 1 ∧
  (∀ b e, Admits rows (first c R b e) (-R.pay R.root b)) ∧
  ∀ r ∈ rows, Terminal c R G E r ∧
    ∀ b e, Compatible c r.1 b e →
      Admits rows (step c R r.1 b e) (r.2 + delta c R r.1 b)

instance (c : Nat) (R : Reader n) (G : Fin n → Bool) (E : Graph)
    (rows : List (Row n)) (w : Nat) : Decidable (Checked c R G E rows w) := by
  unfold Checked
  infer_instance

variable {c : Nat} {R : Reader n} {G : Fin n → Bool} {E : Graph}
  {rows : List (Row n)} {w : Nat}

private theorem weaken {u v : Fin n} {x y : Nat} {d t : Int}
    (h : Obligation R G E u v x y t) (hd : d ≤ t) : Obligation R G E u v x y d := by
  intro hg
  obtain ⟨he, hb⟩ := h hg
  exact ⟨he, by omega⟩

private theorem advance (hf : Flushes c) (k : Key n) (x : Nat) (d : Int) (hx : x ≠ 0)
    (he : k.empty = decide (scan c k.q x = 0)) (e : Bool)
    (h : let j := step c R k (low x) e
         Obligation R G E j.u j.v (x / 2) (scan c j.q (x / 2)) (d + delta c R k (low x))) :
    Obligation R G E k.u k.v x (scan c k.q x) d := by
  have ha : out c k.q (low x) < 2 := Nat.mod_lt _ (by decide)
  have hs := scan_step hf k.q x
  have hy : scan c k.q x / 2 = scan c (next c k.q (low x)) (x / 2) := by omega
  have hb : low (scan c k.q x) = low (out c k.q (low x)) := by
    apply Fin.ext
    change scan c k.q x % 2 = out c k.q (low x) % 2
    omega
  dsimp only [step, delta, Obligation] at h
  unfold Obligation
  rw [last.eq_1 R k.u x, height.eq_1 R k.u x, if_neg hx, if_neg hx]
  by_cases hz : scan c k.q x = 0
  · rw [hz, Nat.zero_div] at hy
    simp only [hz, decide_true] at he
    rw [he, if_pos rfl, if_pos rfl, ← hy] at h
    rw [hz]
    intro hg
    obtain ⟨hedge, hbound⟩ := h hg
    exact ⟨hedge, by omega⟩
  · simp only [hz, decide_false] at he
    simp only [he, Bool.false_eq_true, ↓reduceIte] at h
    rw [last.eq_1 R k.v (scan c k.q x), height.eq_1 R k.v (scan c k.q x),
        if_neg hz, if_neg hz, hb, hy]
    intro hg
    obtain ⟨hedge, hbound⟩ := h hg
    exact ⟨hedge, by omega⟩

/-- Use the true emptiness flag of the remaining output at every cut.
The actual path therefore cannot disappear through an inconsistent guess. -/
private theorem Checked.suffix (h : Checked c R G E rows w) (x : Nat) (hx : 0 < x)
    (k : Key n) (d : Int) (hk : Admits rows k d) (he : k.empty = decide (scan c k.q x = 0)) :
    Obligation R G E k.u k.v x (scan c k.q x) d := by
  induction x using Nat.strongRecOn generalizing k d with
  | ind x ih =>
    obtain ⟨⟨j, t⟩, hj, rfl, hd⟩ := hk
    obtain ⟨ht, hs⟩ := h.2.2.2.2.2 (j, t) hj
    apply weaken _ hd
    by_cases h1 : x = 1
    · subst x
      exact ht he
    let e := decide (scan c (next c j.q (low x)) (x / 2) = 0)
    have hc : Compatible c j (low x) e := by
      unfold Compatible
      rw [he, scan_step h.1]
      simp [e, Nat.mul_eq_zero]
    apply advance h.1 j x t (by omega) he e
    exact ih (x / 2) (by omega) (by omega) _ _ (hs (low x) e hc) rfl

/-- Soundness for the actual scanner tick, with no width parameter. -/
theorem Checked.sound (h : Checked c R G E rows w) : Covers c R G E := by
  intro x
  have ⟨hf, _, h0, h1, hi, _⟩ := h
  by_cases hz : x = 0
  · exact hz.symm ▸ h0
  by_cases ho : x = 1
  · exact ho.symm ▸ h1
  let e := decide (scan c (next c 0 (low x)) (x / 2) = 0)
  have hs := h.suffix (x / 2) (by omega) _ _ (hi (low x) e) rfl
  dsimp only [first, Obligation] at hs
  unfold Holds Obligation
  rw [tick_step hf, last.eq_1 R R.root x, height.eq_1 R R.root x, if_neg hz, if_neg hz]
  intro hg
  obtain ⟨hedge, hbound⟩ := hs hg
  exact ⟨hedge, by omega⟩

theorem Checked.nonempty (h : Checked c R G E rows w) : G (last R R.root w) = true := h.2.1

/-- An independently checked price inequality composes with any covered
graph. This conclusion alone says nothing about reaching the guard. -/
theorem Covers.priced (h : Covers c R G E) (p : Nat → Int)
    (hp : ∀ i j b, E i j = some b → b + p j ≤ p i)
    (x : Nat) (hg : G (last R R.root x) = true) :
    height R R.root (tick c x) + p (R.label (last R R.root (tick c x))) ≤
    height R R.root x + p (R.label (last R R.root x)) := by
  have hx := h x hg
  unfold Fits at hx
  cases he : E (R.label (last R R.root x)) (R.label (last R R.root (tick c x))) with
  | none => simp [he] at hx
  | some b =>
    have := hp _ _ _ he
    simp [he] at hx
    omega

end OELCoverage
