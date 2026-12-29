import OELGrouping
import OELGroupingCycles

/-!
# Combine independently proved exclusions of signed width changes

Read the trace from right to left. Keep its longest prefix which is a
proper suffix of some excluded word (or the empty word). Prepending
one move can complete an exclusion or change this context. No reader
state from any of the individual proofs is needed here.
-/

namespace OELGrouping.Exclusions
open SmallMachineSlow (tick run)
open SmallMachineRegular (width)
open Cycles

abbrev Word := List Int

/-- Every tick, including a tick on zero, must have a listed move. -/
def Alphabet (c : Nat) (A : Word) : Prop := ∀ x, gain c x ∈ A

/-- Each entry can be supplied by a different proof of Tracks.excludes,
or indeed by any proof about the same scanner. -/
def Avoids (c : Nat) (F : List Word) : Prop :=
  ∀ w ∈ F, ∀ x t, trace c x t ≠ w

variable {c : Nat} {A : Word} {F : List Word} {a b d : Int}

theorem alphabet_of_tracks {n : Nat} {g : Graph n} {v : Nat → Fin n}
    (h : Tracks c g v) (ha : ∀ i, g.move i ∈ A) : Alphabet c A := by
  intro x
  rw [← (h x).2]
  exact ha _

theorem Avoids.append {G : List Word} (h : Avoids c F) (k : Avoids c G) :
    Avoids c (F ++ G) := by
  intro w hw
  exact (List.mem_append.mp hw).elim (h w) (k w)

/-- All proper suffixes, including the empty one for nonempty words. -/
def proper : Word → List Word
  | [] => []
  | _ :: w => w :: proper w

/-- Even before sharing suffixes the list grows only additively. -/
theorem raw_size (F : List Word) :
    ([] :: F.flatMap proper).length = (F.map List.length).sum + 1 := by
  have len (w : Word) : (proper w).length = w.length := by
    induction w <;> simp_all [proper]
  simp [List.length_flatMap, len]

def states (F : List Word) := ([] :: F.flatMap proper).eraseDups

private theorem dedup_size (xs : List Word) : xs.eraseDups.length ≤ xs.length := by
  match xs with
  | [] => simp
  | x :: ys =>
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    exact Nat.succ_le_succ (Nat.le_trans (dedup_size _) (List.length_filter_le _ ys))
termination_by xs.length
decreasing_by have := List.length_filter_le (fun y => !(y == x)) ys; simp; omega

theorem states_size (F : List Word) : (states F).length ≤ (F.map List.length).sum + 1 :=
  Nat.le_trans (dedup_size _) (Nat.le_of_eq (raw_size F))

abbrev Vertex (F : List Word) := {s // s ∈ states F}

private theorem empty_mem : [] ∈ states F := by simp [states]

private theorem tail_mem {i : Int} {s : Word} (h : i :: s ∈ F ∨ i :: s ∈ states F) :
    s ∈ states F := by
  have sub (w : Word) (hw : i :: s ∈ proper w) : s ∈ proper w := by
    induction w with
    | nil => contradiction
    | cons j u ih =>
      rcases List.mem_cons.mp hw with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · exact List.mem_cons_of_mem _ (ih ht)
  simp only [states, List.mem_eraseDups, List.mem_cons, List.mem_flatMap] at h ⊢
  right
  rcases h with hw | he | ⟨w, hw, hs⟩
  · exact ⟨_, hw, List.mem_cons_self ..⟩
  · contradiction
  · exact ⟨_, hw, sub w hs⟩

def candidates (F : List Word) (w : Word) :=
  (states F).filter fun s => decide (s <+: w)

private theorem matching {s w : Word} : s ∈ candidates F w ↔ s ∈ states F ∧ s <+: w := by
  simp [candidates]

private theorem nonempty (F : List Word) (w : Word) : candidates F w ≠ [] :=
  List.ne_nil_of_mem (matching.mpr ⟨empty_mem, List.nil_prefix⟩)

def context (F : List Word) (w : Word) : Vertex F :=
  ⟨List.maxOn List.length (candidates F w) (nonempty F w),
    (matching.mp List.maxOn_mem).1⟩

theorem context_prefix (F : List Word) (w : Word) : (context F w).val <+: w :=
  (matching.mp (List.maxOn_mem (xs := candidates F w) (f := List.length)
    (h := nonempty F w))).2

/-- A complete match after prepending i can be checked on the saved
context alone. The same holds for every partial match. -/
theorem prefix_iff {s : Word} (hs : s ∈ F ∨ s ∈ states F) (i : Int) (w : Word) :
    s <+: i :: (context F w).val ↔ s <+: i :: w := by
  cases s with
  | nil => simp
  | cons j s =>
    rw [List.cons_prefix_cons, List.cons_prefix_cons]
    exact and_congr_right fun _ =>
      ⟨fun h => h.trans (context_prefix _ _), fun h =>
        List.prefix_of_prefix_length_le h (context_prefix _ _)
          (List.le_apply_maxOn_of_mem (f := List.length) (matching.mpr ⟨tail_mem hs, h⟩))⟩

theorem context_step (F : List Word) (i : Int) (w : Word) :
    context F (i :: (context F w).val) = context F (i :: w) := by
  have eq : candidates F (i :: (context F w).val) = candidates F (i :: w) := by
    apply List.filter_congr
    intro s hs
    simp only [prefix_iff (.inr hs) i w]
  generalize (context F w).val = t at eq ⊢
  apply Subtype.ext
  simp only [context, eq]

def Allowed (F : List Word) (i : Int) (s : Word) : Prop :=
  ∀ w ∈ F, ¬ w <+: i :: s

instance (F : List Word) (i : Int) (s : Word) : Decidable (Allowed F i s) := by
  unfold Allowed
  infer_instance

theorem allowed_iff (F : List Word) (i : Int) (w : Word) :
    Allowed F i (context F w).val ↔ Allowed F i w := by
  unfold Allowed
  exact forall_congr' fun _ => forall_congr' fun h => not_congr (prefix_iff (.inl h) i w)

/-- Edges point from a whole word's context to the context of its tail.
The signed weight is scaled excess growth over the proposed rate a/b. -/
def Edge (A : Word) (F : List Word) (a b : Int) (s : Vertex F) (z : Int) (t : Vertex F) : Prop :=
  ∃ i ∈ A, Allowed F i t.val ∧ s = context F (i :: t.val) ∧ z = b * i - a

instance (A : Word) (F : List Word) (a b : Int) (s : Vertex F) (z : Int) (t : Vertex F) :
    Decidable (Edge A F a b s z t) := by
  unfold Edge
  infer_instance

/-- A prefix of a trace is itself a trace, even if we start mid-orbit. -/
private theorem prefix_trace {w : Word} {x t : Nat} (h : w <+: trace c x t) :
    w = trace c x w.length := by
  induction t generalizing w x with
  | zero => simp [trace] at h; subst w; rfl
  | succ t ih =>
    cases w with
    | nil => rfl
    | cons i s =>
      obtain ⟨rfl, hs⟩ := List.cons_prefix_cons.mp h
      exact congrArg (gain c x :: ·) (ih hs)

private theorem run_succ (c x t : Nat) : run c x (t+1) = run c (tick c x) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (tick c) ih

/-- Only the sources of the edges traversed need to satisfy the premises.
The final vertex may leave the permitted region. -/
theorem walkOn {P : Nat → Prop} (ha : ∀ x, P x → gain c x ∈ A)
    (hf : ∀ w ∈ F, ∀ x t, P x → trace c x t ≠ w) (a b : Int) (x t : Nat)
    (region : ∀ k, k < t → P (run c x k)) :
    Walk (Edge A F a b) (context F (trace c x t)) (context F [])
      (b * ((width (run c x t) : Int) - width x) - a * t) := by
  induction t generalizing x with
  | zero => simpa [trace, run] using Walk.nil (E := Edge A F a b) (context F [])
  | succ t ih =>
    have here : P x := region 0 (by omega)
    let i := gain c x
    let w := trace c (tick c x) t
    have ok : Allowed F i w := by
      intro u hu hp
      exact hf u hu x u.length here (prefix_trace (x := x) (t := t+1) hp).symm
    have e : Edge A F a b (context F (i :: w)) (b * i - a) (context F w) :=
      ⟨i, ha x here, (allowed_iff F i w).mpr ok, (context_step F i w).symm, rfl⟩
    have eq : b * ((width (run c x (t+1)) : Int) - width x) - a * (↑(t+1) : Int) =
        (b * i - a) + (b * ((width (run c (tick c x) t) : Int) - width (tick c x)) - a * t) := by
      simp only [run_succ, i, gain, Int.mul_sub, Int.natCast_succ, Int.mul_add, Int.mul_one]
      omega
    rw [eq]
    refine .cons e (ih _ ?_)
    intro k hk
    rw [← run_succ]
    exact region _ (by omega)

theorem walk (ha : Alphabet c A) (hf : Avoids c F) (a b : Int) (x t : Nat) :
    Walk (Edge A F a b) (context F (trace c x t)) (context F [])
      (b * ((width (run c x t) : Int) - width x) - a * t) :=
  walkOn (P := fun _ => True) (fun y _ => ha y) (fun w hw y j _ => hf w hw y j)
    a b x t (fun _ _ => trivial)

/-- A finite check, one inequality per legal context and move. Only the
difference from the empty context matters, so prices may be signed. -/
def Checked (A : Word) (F : List Word) (a b d : Int) (p : Vertex F → Int) : Prop :=
  0 < b ∧ ∀ t ∈ (states F).attach,
    p t - p (context F []) ≤ d ∧
    ∀ i ∈ A, Allowed F i t.val → b * i - a + p t ≤ p (context F (i :: t.val))

instance (A : Word) (F : List Word) (a b d : Int) (p : Vertex F → Int) :
    Decidable (Checked A F a b d p) := by unfold Checked; infer_instance

/-- Optional price proposal for small graphs. Each round extends the
best known walks by one edge. This computation need not be trusted.
Only a successful Checked test licenses a width bound. -/
def propose (A : Word) (F : List Word) (a b : Int) : Vertex F → Int :=
  let vs := (states F).attach
  let start := vs.map fun t => (t, (0 : Int))
  let round := fun (prev : List (Vertex F × Int)) =>
    let offers := prev.flatMap fun (t, price) =>
      A.filterMap fun i =>
        if Allowed F i t.val then some (context F (i :: t.val), b * i - a + price) else none
    prev.map fun (s, old) =>
      (s, offers.foldl (fun best (u, cost) => if s = u then max best cost else best) old)
  let table := Nat.repeat round (vs.length - 1) start
  fun s => (table.lookup s).getD 0

variable {p : Vertex F → Int}

theorem Checked.potential (h : Checked A F a b d p) : Potential (Edge A F a b) p := by
  rintro _ _ t ⟨i, hi, ok, rfl, rfl⟩
  exact (h.2 t (List.mem_attach ..)).2 i hi ok

theorem Checked.bound (h : Checked A F a b d p) (ha : Alphabet c A) (hf : Avoids c F)
    (x t : Nat) : b * ((width (run c x t) : Int) - width x) ≤ a * t + d := by
  have := h.potential.bound (walk ha hf a b x t)
  have := (h.2 (context F (trace c x t)) (List.mem_attach ..)).1
  omega

/-- Worst one-tick nonnegative excess. Zero also covers an empty alphabet. -/
def excess (A : Word) (a b : Int) : Int :=
  (0 :: A.map (fun i => b * i - a)).max (by simp)

def allowance (A : Word) (F : List Word) (a b : Int) : Int :=
  (((states F).length - 1 : Nat) : Int) * excess A a b

/-- At a given positive denominator, bounding all closed walks by a/b
is equivalent to the existence of a checkable integer certificate.
A submitted certificate may of course have a smaller additive constant. -/
theorem cycle_iff_checked (hb : 0 < b) :
    NoPositiveCycle (Edge A F a b) ↔ ∃ p, Checked A F a b (allowance A F a b) p := by
  have nonneg : 0 ≤ excess A a b := List.le_max_of_mem (List.mem_cons_self ..)
  have cap : ∀ ⦃s z t⦄, Edge A F a b s z t → z ≤ excess A a b := by
    rintro _ _ _ ⟨i, hi, _, _, rfl⟩
    unfold excess
    apply List.le_max_of_mem
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
  refine ⟨fun hc => ?_, fun ⟨_, h⟩ => h.potential.noPositiveCycle⟩
  obtain ⟨p, hp, bounds⟩ := (cycle_iff (states F).attach (List.mem_attach _) _ nonneg cap).mp hc
  simp only [List.length_attach] at bounds
  refine ⟨p, hb, fun t _ => ⟨?_, fun i hi ok => hp ⟨i, hi, ok, rfl, rfl⟩⟩⟩
  unfold allowance
  have := (bounds t).2
  have := (bounds (context F [])).1
  omega

/-- The cycle-mean bound for every input and every finite horizon. -/
theorem bound_of_cycles (ha : Alphabet c A) (hf : Avoids c F) (hb : 0 < b)
    (hc : NoPositiveCycle (Edge A F a b)) (x t : Nat) :
    b * ((width (run c x t) : Int) - width x) ≤ a * t + allowance A F a b := by
  obtain ⟨_, h⟩ := (cycle_iff_checked hb).mp hc
  exact h.bound ha hf x t

end OELGrouping.Exclusions
