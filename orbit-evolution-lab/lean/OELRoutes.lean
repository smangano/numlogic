import SmallMachineSlow

/-!
# Distinguishing low prefixes for scanner 14031

A finite Myhill–Nerode lower bound. Each pair of prefixes has a common
positive continuation forcing distinct outputs. The separator needs
only to distinguish the two specified first entrances to zero. For a
Positive clock, the relevant observation is the first hitting time mod 3.
No hypothesis is needed about which other inputs ever reach zero.
-/

namespace OELRoutes
open SmallMachineSlow

/-- The transition reads a bit. Output is observed only at end of word. -/
structure Reader (n : Nat) where
  start : Fin n
  step : Fin n → Bit → Fin n
  output : Fin n → Nat

variable {n : Nat}

/-- Canonical low-bit-first input. Zero is the empty word. -/
def Reader.read (r : Reader n) (s : Fin n) (x : Nat) : Fin n :=
  if x = 0 then s else r.read (r.step s (low x)) (x/2)
termination_by x
decreasing_by omega

def Reader.label (r : Reader n) (x : Nat) := r.output (r.read r.start x)

/-- Exactly k bits, including zeros up to the cut. -/
def Reader.takeBits (r : Reader n) (s : Fin n) (p : Nat) : Nat → Fin n
  | 0 => s
  | k+1 => r.takeBits (r.step s (low p)) (p/2) k

theorem Reader.append (r : Reader n) (s : Fin n) {k p h : Nat}
    (hp : p < 2^k) (hh : 0 < h) :
    r.read s (p + 2^k*h) = r.read (r.takeBits s p k) h := by
  induction k generalizing s p with
  | zero =>
    have : p = 0 := by omega
    simp [this, takeBits]
  | succ k ih =>
    rw [Nat.pow_succ] at hp
    rw [Nat.pow_succ, Nat.mul_comm (2^k), Nat.mul_assoc]
    have pos : 0 < 2^k*h := Nat.mul_pos (Nat.pow_pos (by decide)) hh
    have bit : low (p + 2 * (2^k*h)) = low p := Fin.ext (by simp [low])
    rw [read, if_neg (by omega), bit,
      show (p + 2 * (2^k*h))/2 = p/2 + 2^k*h by omega, takeBits, ih _ (by omega)]

/-- The first zero occurs after t positive steps. Its predecessor is e. -/
def Via (x t e : Nat) : Prop :=
  0 < t ∧ run 14031 x t = 0 ∧ run 14031 x (t-1) = e ∧
    ∀ i, i < t → 0 < run 14031 x i

def Separates (r : Reader n) : Prop :=
  ∀ x t y u, Via x t 1 → Via y u 2 → r.label x ≠ r.label y

/-- Allow arbitrary natural outputs. Only edges out of positive inputs
are tested. There is no equation at the outgoing edge of zero. -/
def Clock (r : Reader n) : Prop :=
  ∀ x, 0 < x → r.label (tick 14031 x) = (r.label x + 1) % 3

theorem Via.phase {x t e : Nat} (hx : Via x t e) {r : Reader n} (law : Clock r) :
    r.label 0 % 3 = (r.label x + t) % 3 := by
  have phase (i : Nat) (hi : i ≤ t) :
      r.label (run 14031 x i) % 3 = (r.label x + i) % 3 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [run, law _ (hx.2.2.2 i hi), Nat.mod_mod,
        ← Nat.mod_add_mod, ih (by omega), Nat.mod_add_mod, Nat.add_assoc]
  simpa only [hx.2.1] using phase t (Nat.le_refl t)

/-- An invariant is preserved as far as the last positive input. -/
theorem lastLabel (r : Reader n) (step : ∀ x, 2 < x → r.label (tick 14031 x) = r.label x)
    {x t e : Nat} (via : Via x t e) : r.label x = r.label e := by
  have same (i : Nat) (hi : i < t) :
      r.label x = r.label (run 14031 x i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have next := via.2.2.2 _ hi
      have pos := via.2.2.2 i (by omega)
      rw [run] at next ⊢
      have large : 2 < run 14031 x i := by
        rcases show run 14031 x i = 1 ∨ run 14031 x i = 2 ∨ 2 < run 14031 x i
          by omega with h | h | h
        · rw [h, show tick 14031 1 = 0 by decide +kernel] at next
          omega
        · rw [h, show tick 14031 2 = 0 by decide +kernel] at next
          omega
        · exact h
      exact (ih (by omega)).trans (step _ large).symm
  rw [← via.2.2.1]
  exact same _ (Nat.sub_lt via.1 (by decide))

theorem modulus_three {g : Nat} (hg : 2 ≤ g) (dvd : g ∣ 3) : g = 3 := by
  have small := Nat.le_of_dvd (by decide : 0 < 3) dvd
  rcases show g = 2 ∨ g = 3 by omega with h | h
  · subst g
    exact False.elim (by revert dvd; decide)
  · exact h

/-! A checked four-bit table for replaying many orbit segments. -/

private def block (q : State) (p : Nat) : Nat → Nat × State
  | 0 => (0, q)
  | k+1 =>
    let tail := block (next 14031 q (low p)) (p/2) k
    (out 14031 q (low p) + 2 * tail.1, tail.2)

private theorem split_scan (q : State) {p k : Nat} (hp : p < 2^k) (h : Nat) :
    scan 14031 q (p + 2^k*h) =
    (block q p k).1 + 2^k * scan 14031 (block q p k).2 h := by
  induction k generalizing p q with
  | zero =>
    have : p = 0 := by omega
    simp [this, block]
  | succ k ih =>
    rw [Nat.pow_succ] at hp
    have bit : low (p + 2 * (2^k*h)) = low p := Fin.ext (by simp [low])
    rw [Nat.pow_succ, Nat.mul_comm (2^k), Nat.mul_assoc, scan_step (by decide +kernel), bit,
      show (p + 2 * (2^k*h))/2 = p/2 + 2^k*h by omega, ih _ (by omega)]
    simp only [block, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- Six bits per (state, nibble), low four for the emissions and high two
for the next state. The finite identity below checks the packed constant. -/
private def entry (q p : Nat) :=
  (0x94a2e42663c87628dc86e9e028b9259a72098a371dbaf8212a592798920b89d71fba1823
    >>> (6 * (16*q+p))) % 64

private theorem entry_ok : ∀ (q : State) (p : Fin 16),
    entry q.val p.val % 16 = (block q p.val 4).1 ∧
    entry q.val p.val / 16 = (block q p.val 4).2.val := by decide +kernel

private def scan4 (q x : Nat) : Nat → Nat
  | 0 => 0
  | t+1 =>
    if x = 0 then (3 >>> q) else
    let d := entry q (x%16)
    d%16 + 16 * scan4 (d/16) (x/16) t

private theorem scan4_eq (q : State) (x t : Nat) (ht : x < t) :
    scan4 q.val x t = scan 14031 q x := by
  induction t generalizing q x with
  | zero => omega
  | succ t ih =>
    rw [scan4]
    split
    · subst x
      rw [scan_zero]
      exact (show ∀ s : State, 3 >>> s.val = flush 14031 s by decide +kernel) q
    · let p : Fin 16 := ⟨x%16, by omega⟩
      have h := split_scan q (p := p.val) (k := 4) p.isLt (x/16)
      rw [show p.val + 2^4*(x/16) = x from Nat.mod_add_div x 16] at h
      dsimp only
      rw [show x%16 = p.val from rfl, (entry_ok q p).1, (entry_ok q p).2, ih _ _ (by omega)]
      exact h.symm

private def replayTick (x : Nat) := scan4 0 x (x+1) / 2

private theorem replayTick_eq (x : Nat) : replayTick x = tick 14031 x :=
  congrArg (· / 2) (scan4_eq 0 x (x+1) (by omega))

/-- Reject any zero seen before the requested number of steps. -/
def reaches (x e : Nat) : Nat → Bool
  | 0 => false
  | t+1 => x != 0 && if t = 0 then x == e && replayTick x == 0
    else reaches (replayTick x) e t

private theorem run_shift (x t : Nat) :
    run 14031 x (t+1) = run 14031 (tick 14031 x) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (tick 14031) ih

theorem reaches_sound {x e t : Nat} (h : reaches x e t = true) : Via x t e := by
  induction t generalizing x with
  | zero => contradiction
  | succ t ih =>
    simp only [reaches, replayTick_eq, Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨pos, h⟩ := h
    split at h
    · subst t
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨by decide, h.2, h.1, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst i
      exact Nat.pos_of_ne_zero pos
    obtain ⟨ht, last, prev, earlier⟩ := ih h
    refine ⟨by omega, (run_shift x t).trans last, ?_, ?_⟩
    · rw [Nat.add_sub_cancel, show t = t-1+1 by omega, run_shift]
      exact prev
    · intro i hi
      cases i with
      | zero => exact Nat.pos_of_ne_zero pos
      | succ i => rw [run_shift]; exact earlier i (by omega)

/-- A positive continuation, the total steps to zero, and its predecessor. -/
structure Fact where
  h : Nat
  steps : Nat
  exit : Nat

structure Row where
  k : Nat
  p : Nat
  facts : List Fact

def Row.word (a : Row) (h : Nat) := a.p + 2^a.k*h

def Row.Good (a : Row) : Prop :=
  a.p < 2^a.k ∧ ∀ f ∈ a.facts, 0 < f.h ∧ (f.exit = 1 ∨ f.exit = 2) ∧
    reaches (a.word f.h) f.exit f.steps = true

instance (a : Row) : Decidable a.Good := by unfold Row.Good; infer_instance

inductive Mode where
  | separator
  | clock
  | both

def Mode.Law (m : Mode) (r : Reader n) : Prop :=
  match m with
  | .separator => Separates r
  | .clock => Clock r
  | .both => Separates r ∨ Clock r

def Mode.Diff (m : Mode) (f g : Fact) : Prop :=
  match m with
  | .separator => f.exit ≠ g.exit
  | .clock => f.steps % 3 ≠ g.steps % 3
  | .both => f.exit ≠ g.exit ∧ f.steps % 3 ≠ g.steps % 3

instance (m : Mode) (f g : Fact) : Decidable (m.Diff f g) := by
  cases m <;> unfold Mode.Diff <;> infer_instance

/-- Merge the two lists by continuation. The generator sorts and deduplicates
each list by h. An unordered list can miss a witness, but any match found
still certifies a shared continuation. Fuel bounds the number of advances. -/
private def matchFacts (m : Mode) (as bs : List Fact) : Nat → Bool
  | 0 => false
  | fuel+1 =>
    match as, bs with
    | f::fs, g::gs =>
      if f.h < g.h then matchFacts m fs bs fuel
      else if g.h < f.h then matchFacts m as gs fuel
      else decide (m.Diff f g) || matchFacts m fs gs fuel
    | _, _ => false

private theorem matchFacts_sound {m : Mode} {as bs : List Fact} {fuel : Nat}
    (found : matchFacts m as bs fuel = true) :
    ∃ f ∈ as, ∃ g ∈ bs, f.h = g.h ∧ m.Diff f g := by
  induction fuel generalizing as bs with
  | zero => contradiction
  | succ fuel ih =>
    cases as with
    | nil => contradiction
    | cons f fs =>
      cases bs with
      | nil => contradiction
      | cons g gs =>
        rw [matchFacts] at found
        split at found
        · obtain ⟨a,ha,h⟩ := ih found
          exact ⟨a,List.mem_cons_of_mem _ ha,h⟩
        split at found
        · obtain ⟨a,ha,b,hb,h⟩ := ih found
          exact ⟨a,ha,b,List.mem_cons_of_mem _ hb,h⟩
        rw [Bool.or_eq_true] at found
        rcases found with d|d
        · exact ⟨f,List.mem_cons_self,g,List.mem_cons_self,by omega,of_decide_eq_true d⟩
        obtain ⟨a,ha,b,hb,h⟩ := ih d
        exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,h⟩

def Distinguishes (m : Mode) (a b : Row) : Prop :=
  matchFacts m a.facts b.facts (a.facts.length + b.facts.length) = true

instance (m : Mode) (a b : Row) : Decidable (Distinguishes m a b) := by
  unfold Distinguishes; infer_instance

/-- Check each orbit once per row. The pair tests use only the stored data. -/
def Valid (m : Mode) (rows : List Row) : Prop :=
  (∀ a ∈ rows, a.Good) ∧ rows.Pairwise (Distinguishes m)

instance (m : Mode) (rows : List Row) : Decidable (Valid m rows) := by
  unfold Valid; infer_instance

variable {m : Mode} {rows : List Row}

private theorem Distinguishes.distinct {a b : Row} (hab : Distinguishes m a b)
    (ha : a.Good) (hb : b.Good) (r : Reader n) (law : m.Law r) :
    r.takeBits r.start a.p a.k ≠ r.takeBits r.start b.p b.k := by
  obtain ⟨f, hf, g, hg, same, diff⟩ := matchFacts_sound hab
  obtain ⟨pf, ef, tf⟩ := ha.2 f hf
  obtain ⟨pg, eg, tg⟩ := hb.2 g hg
  have left := reaches_sound tf
  have right := reaches_sound tg
  intro eq
  have labels : r.label (a.word f.h) = r.label (b.word g.h) := by
    rw [Reader.label, Reader.label, Row.word, Row.word, r.append _ ha.1 pf,
      r.append _ hb.1 pg, eq, same]
  have sep (h : Separates r) (d : f.exit ≠ g.exit) : False := by
    rcases ef with e | e <;> rcases eg with e' | e' <;>
      rw [e] at left <;> rw [e'] at right
    · exact d (e.trans e'.symm)
    · exact h _ _ _ _ left right labels
    · exact h _ _ _ _ right left labels.symm
    · exact d (e.trans e'.symm)
  have clk (h : Clock r) (d : f.steps % 3 ≠ g.steps % 3) : False := by
    have phase := (left.phase h).symm.trans (right.phase h)
    rw [labels] at phase
    omega
  cases m with
  | separator => exact sep law diff
  | clock => exact clk law diff
  | both => exact Or.elim law (fun h => sep h diff.1) (fun h => clk h diff.2)

theorem countStates (xs ys : List (Fin n)) (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have mem : x ∈ ys := sub List.mem_cons_self
    have rest : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hy))
    have bound := ih _ tail rest
    rw [List.length_erase_of_mem mem] at bound
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

theorem Valid.bound (h : Valid m rows) (r : Reader n) (law : m.Law r) : rows.length ≤ n := by
  let states := rows.map (fun a => r.takeBits r.start a.p a.k)
  have nd : states.Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact h.2.imp_of_mem fun {a b} ha hb diff => Distinguishes.distinct diff (h.1 a ha) (h.1 b hb) r law
  have sub : states ⊆ List.finRange n := by intro x _; simp
  simpa only [states, List.length_map, List.length_finRange] using countStates _ _ nd sub

end OELRoutes
