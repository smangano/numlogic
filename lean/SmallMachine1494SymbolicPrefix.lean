import SmallMachine1494Symbolic

/-!
# Necessary language tests for the symbolic lift search

Cut a child wherever its projection is cut. The first parity of the
discarded suffix supplies the new terminal bit. This keeps the initial
zero for a prefix, but taking an interior factor loses that condition.
-/

namespace SmallMachine1494Symbolic
open SmallMachineSlow SmallMachine1494Lift

theorem initial_append (u v : List Tag) (r : Bit) :
    initial (u ++ v) r = initial u (initial v r) := by
  cases u <;> rfl

/-- A split on the projected side gives the corresponding split in the child. -/
theorem project_split {v x y : List Tag} {r : Bit} (h : project v r = x ++ y) :
    ∃ s t, v = s ++ t ∧ project s (initial t r) = x ∧ project t r = y := by
  induction x generalizing v with
  | nil => exact ⟨[], v, rfl, rfl, h⟩
  | cons a x ih =>
    cases v with
    | nil => simp [project] at h
    | cons b v =>
      rw [project, List.cons_append, List.cons.injEq] at h
      obtain ⟨s, t, rfl, hx, hy⟩ := ih h.2
      refine ⟨b :: s, t, rfl, ?_, hy⟩
      rw [project, hx, ← initial_append, h.1]

theorem project_append (s t : List Tag) (r : Bit) :
    project (s ++ t) r = project s (initial t r) ++ project t r := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [List.cons_append, project, initial_append, ih, project, List.cons_append]

theorem project_cut (v : List Tag) (r : Bit) (i : Nat) :
    project (v.take i) (initial (v.drop i) r) = (project v r).take i ∧
    project (v.drop i) r = (project v r).drop i := by
  induction i generalizing v with
  | zero => simp [project]
  | succ i ih =>
    cases v with
    | nil => simp [project]
    | cons t v =>
      have start : initial (v.take i) (initial (v.drop i) r) = initial v r := by
        rw [← initial_append, List.take_append_drop]
      simp only [List.take_succ_cons, List.drop_succ_cons, project, start, (ih v).1, (ih v).2,
        and_self]

def Prefixes (L : List Tag → Prop) (w : List Tag) : Prop :=
  ∃ t, L (w ++ t)

def Factors (L : List Tag → Prop) (w : List Tag) : Prop :=
  ∃ s t, L (s ++ w ++ t)

variable {L : List Tag → Prop}

/-- In a deterministic recognizer we can treat all live states as accepting.
This includes the empty prefix, which is allowed by Certificate. -/
theorem Certificate.prefixes (c : Certificate L) : Certificate (Prefixes L) where
  base := ⟨[], c.base⟩
  closed := by
    rintro w ⟨u, hu⟩
    obtain ⟨v, d, r, hv, h0, eq⟩ := c.closed _ hu
    rw [← List.append_assoc] at eq
    obtain ⟨s, t, rfl, hs, _⟩ := project_split eq
    exact ⟨s, d, initial t r, ⟨t, hv⟩, (initial_append s t r).symm.trans h0, hs⟩

/-- Every factor lifts to a factor of an accepted word. Only the portion
above the factor is retained, with no left padding and either initial bit. -/
theorem Certificate.factor_lift (c : Certificate L) {w : List Tag} (hw : Factors L w) :
    ∃ v r, Factors L v ∧ project v r = w := by
  obtain ⟨s, t, h⟩ := hw
  obtain ⟨v, d, r, hv, _, eq⟩ := c.closed _ h
  rw [← List.append_assoc, ← List.append_assoc, List.append_assoc _ w t] at eq
  obtain ⟨a, b, rfl, _, hb⟩ := project_split eq
  obtain ⟨f, g, rfl, hf, _⟩ := project_split hb
  exact ⟨f, initial g r, ⟨a, g, by rwa [List.append_assoc]⟩, hf⟩

/-- Lift with a free initial bit at each level, ignoring padding. -/
def LiftDepth : Nat → List Tag → Prop
  | 0, _ => True
  | n+1, w => ∃ v r, project v r = w ∧ LiftDepth n v

theorem Certificate.factor_depth (c : Certificate L) {w : List Tag}
    (hw : Factors L w) (n : Nat) : LiftDepth n w := by
  induction n generalizing w with
  | zero => trivial
  | succ n ih =>
    obtain ⟨v, r, hv, h⟩ := c.factor_lift hw
    exact ⟨v, r, h, ih hv⟩

/-- A complete deterministic automaton. An undefined transition in the
trimmed graph below corresponds to leaving its live part. -/
structure Recognizer (m : Nat) where
  start : Fin m
  step : Fin m → Tag → Fin m
  final : Fin m → Prop

namespace Recognizer

variable {m : Nat} (D : Recognizer m)

def run (q : Fin m) (w : List Tag) := w.foldl D.step q
def accepts (w : List Tag) := D.final (D.run D.start w)
def reachable (q : Fin m) := ∃ w, D.run D.start w = q
def live (q : Fin m) := ∃ w, D.final (D.run q w)
def Vertex := {q : Fin m // D.reachable q ∧ D.live q}

theorem run_append (q : Fin m) (u v : List Tag) :
    D.run q (u ++ v) = D.run (D.run q u) v := List.foldl_append

theorem prefix_iff (w : List Tag) :
    Prefixes D.accepts w ↔ D.live (D.run D.start w) := by
  simp only [Prefixes, accepts, live, run_append]

/-- Keep just the reachable live states. Each letter has at most one
destination there, since the underlying transition is deterministic. -/
inductive Walk : D.Vertex → List Tag → D.Vertex → Prop
  | nil (q) : Walk q [] q
  | cons {q p s : D.Vertex} {a w} :
      D.step q.val a = p.val → Walk p w s → Walk q (a :: w) s

theorem walk_iff (q s : D.Vertex) (w : List Tag) :
    D.Walk q w s ↔ D.run q.val w = s.val := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons e _ ih => simp only [run, List.foldl_cons, e]; exact ih
  · induction w generalizing q with
    | nil =>
      intro h
      have : q = s := Subtype.ext h
      subst s
      exact .nil _
    | cons a w ih =>
      intro h
      change D.run (D.step q.val a) w = s.val at h
      obtain ⟨u, hu⟩ := q.property.1
      obtain ⟨v, hv⟩ := s.property.2
      have reach : D.reachable (D.step q.val a) :=
        ⟨u ++ [a], by rw [run_append, hu]; rfl⟩
      have ok : D.live (D.step q.val a) :=
        ⟨w ++ v, by rw [run_append, h]; exact hv⟩
      let p : D.Vertex := ⟨D.step q.val a, reach, ok⟩
      exact .cons (p := p) rfl (ih p h)

/-- The initial state lies in the graph because the word [1] is accepted. -/
def root (c : Certificate D.accepts) : D.Vertex :=
  ⟨D.start, ⟨[], rfl⟩, ⟨[1], c.base⟩⟩

theorem prefix_walk_iff (c : Certificate D.accepts) (w : List Tag) :
    Prefixes D.accepts w ↔ ∃ s, D.Walk (D.root c) w s := by
  rw [prefix_iff]
  constructor
  · intro h
    exact ⟨⟨_, ⟨w, rfl⟩, h⟩, (D.walk_iff _ _ _).mpr rfl⟩
  · rintro ⟨s, h⟩
    have eq : D.run D.start w = s.val := (D.walk_iff _ _ _).mp h
    rw [eq]
    exact s.property.2

/-- In the trimmed graph every walk starting at the root may be accepted.
The resulting language still satisfies the padded symbolic criterion. -/
theorem walk_certificate (c : Certificate D.accepts) :
    Certificate (fun w => ∃ s, D.Walk (D.root c) w s) := by
  have eq : Prefixes D.accepts = fun w => ∃ s, D.Walk (D.root c) w s :=
    funext (fun w => propext (D.prefix_walk_iff c w))
  rw [← eq]
  exact c.prefixes

theorem factor_iff (w : List Tag) :
    Factors D.accepts w ↔ ∃ q s, D.Walk q w s := by
  constructor
  · rintro ⟨u, v, h⟩
    have h₁ : D.live (D.run D.start u) :=
      (D.prefix_iff u).mp ⟨w ++ v, by rwa [← List.append_assoc]⟩
    have h₂ : D.live (D.run D.start (u ++ w)) :=
      (D.prefix_iff _).mp ⟨v, h⟩
    exact ⟨⟨_, ⟨u, rfl⟩, h₁⟩, ⟨_, ⟨u ++ w, rfl⟩, h₂⟩,
      (D.walk_iff _ _ _).mpr (D.run_append _ _ _).symm⟩
  · rintro ⟨q, s, h⟩
    obtain ⟨u, hu⟩ := q.property.1
    obtain ⟨v, hv⟩ := s.property.2
    refine ⟨u, v, ?_⟩
    rw [accepts, run_append, run_append, hu, (D.walk_iff _ _ _).mp h]
    exact hv

/-- Walks from any vertex lift to walks, without enforcing the initial bit. -/
theorem walk_lift (c : Certificate D.accepts) {q s w} (h : D.Walk q w s) :
    ∃ v r a b, D.Walk a v b ∧ project v r = w := by
  obtain ⟨v, r, hv, eq⟩ := c.factor_lift ((D.factor_iff _).mpr ⟨q, s, h⟩)
  obtain ⟨a, b, walk⟩ := (D.factor_iff _).mp hv
  exact ⟨v, r, a, b, walk, eq⟩

/-- The state reached by 31 has no accepting continuation. Remove that
state from the numbering to fit the entire live graph in m−1 slots. -/
theorem live_budget (c : Certificate D.accepts) :
    ∃ f : D.Vertex → Fin (m - 1), Function.Injective f := by
  let dead := D.run D.start [3, 1]
  have ne (q : D.Vertex) : q.val ≠ dead := by
    intro e
    obtain ⟨v, hv⟩ := q.property.2
    apply c.no31 [] v
    change D.accepts ([3, 1] ++ v)
    rw [accepts, run_append, ← show q.val = D.run D.start [3, 1] from e]
    exact hv
  let f (q : D.Vertex) : Fin (m - 1) :=
    ⟨if q.val.val < dead.val then q.val.val else q.val.val - 1, by
      have := ne q
      split <;> omega⟩
  refine ⟨f, ?_⟩
  intro p q h
  have he := congrArg Fin.val h
  have hp := ne p
  have hq := ne q
  apply Subtype.ext
  simp only [f] at he
  split at he <;> split at he <;> omega

-- The elementary finite pigeonhole argument of SmallMachineUEnvelopeLower.
theorem collision (n : Nat) (f : Nat → Nat) (bound : ∀ i, f i < n) :
    ∃ a b : Nat, a < b ∧ b ≤ n ∧ f a = f b := by
  induction n generalizing f with
  | zero => have := bound 0; omega
  | succ n ih =>
    by_cases found : ∃ i, i < n+1 ∧ f i = f (n+1)
    · obtain ⟨i,hi,e⟩ := found
      exact ⟨i,n+1,hi,by omega,e⟩
    have avoid (i) (hi : i ≤ n) : f i ≠ f (n+1) :=
      fun e => found ⟨i,by omega,e⟩
    let g := fun i => if f i < f (n+1) then f i else f i - 1
    have bd (i) : g (min i n) < n := by
      have := avoid (min i n) (by omega)
      have := bound (min i n)
      have := bound (n+1)
      unfold g
      split <;> omega
    obtain ⟨a,b,lt,le,e⟩ := ih _ bd
    refine ⟨a,b,lt,by omega,?_⟩
    rw [Nat.min_eq_left (by omega),Nat.min_eq_left le] at e
    have := avoid a (by omega)
    have := avoid b le
    unfold g at e
    split at e <;> split at e <;> omega

/-- At each cut in an accepted word we have a live vertex and a shared
bit. In the first 2(m−1)+1 cuts, one of those pairs must recur. -/
private theorem repeated_pair (c : Certificate D.accepts) {v : List Tag}
    (hv : D.accepts v) (r : Bit) :
    ∃ i j : Nat, i < j ∧ j ≤ 2 * (m - 1) ∧
      D.run D.start (v.take i) = D.run D.start (v.take j) ∧
      initial (v.drop i) r = initial (v.drop j) r := by
  obtain ⟨f, inj⟩ := D.live_budget c
  let vertex (i : Nat) : D.Vertex := ⟨D.run D.start (v.take i), ⟨_, rfl⟩,
    (D.prefix_iff _).mp ⟨v.drop i, by rwa [List.take_append_drop]⟩⟩
  let bit (i : Nat) := initial (v.drop i) r
  let key (i : Nat) := 2 * (f (vertex i)).val + (bit i).val
  have bd (i : Nat) : key i < 2 * (m - 1) := by unfold key; omega
  obtain ⟨i, j, lt, le, eq⟩ := collision _ _ bd
  unfold key at eq
  have vert : vertex i = vertex j := inj (Fin.ext (by omega))
  have same : bit i = bit j := Fin.ext (by omega)
  exact ⟨i, j, lt, le, congrArg Subtype.val vert, same⟩

/-- At least B projected waits force a repeated state and shared bit
at two distinct cuts within those waits, including the final cut. -/
def LoopsAt (B : Nat) : Prop :=
  ∀ {v w : List Tag} {d : Nat} {r : Bit}, D.accepts v → initial v r = 0 →
    project v r = List.replicate d 0 ++ w → B ≤ d →
    ∃ i j : Nat, i < j ∧ j ≤ d ∧
      D.run D.start (v.take i) = D.run D.start (v.take j) ∧
      initial (v.drop i) r = initial (v.drop j) r

theorem pair_loops (c : Certificate D.accepts) : D.LoopsAt (2 * (m - 1)) := by
  intro v _ _ r hv _ _ le
  obtain ⟨i, j, lt, hj, same, bit⟩ := D.repeated_pair c hv r
  exact ⟨i, j, lt, Nat.le_trans hj le, same, bit⟩

/-- A loop in the waiting portion can be cut whenever both the state
and the shared bit agree at its ends. -/
theorem shorten_of_loops (w : List Tag) {B : Nat} (loops : D.LoopsAt B)
    {v : List Tag} {d : Nat} {r : Bit}
    (hv : D.accepts v) (h0 : initial v r = 0) (eq : project v r = List.replicate d 0 ++ w) :
    ∃ u n, D.accepts u ∧ initial u r = 0 ∧ project u r = List.replicate n 0 ++ w ∧
      n < B := by
  induction d using Nat.strongRecOn generalizing v with
  | ind d ih =>
    by_cases small : d < B
    · exact ⟨v, d, hv, h0, eq, small⟩
    obtain ⟨i, j, lt, le, stateEq, bitEq⟩ := loops hv h0 eq (by omega)
    have hi : i ≤ (List.replicate d (0 : Tag)).length := by simp; omega
    have hj : j ≤ (List.replicate d (0 : Tag)).length := by simp; omega
    apply ih (i + (d - j)) (by omega) (v := v.take i ++ v.drop j)
    · rw [accepts, run_append, stateEq, ← run_append, List.take_append_drop]
      exact hv
    · rw [initial_append, ← bitEq, ← initial_append, List.take_append_drop, h0]
    · rw [project_append, ← bitEq, (project_cut v r i).1, (project_cut v r j).2,
        eq, List.take_append_of_le_length hi, List.drop_append_of_le_length hj,
        List.take_replicate, Nat.min_eq_left (by omega), List.drop_replicate,
        ← List.append_assoc, List.replicate_append_replicate]

theorem shorten (w : List Tag) (c : Certificate D.accepts)
    {v : List Tag} {d : Nat} {r : Bit}
    (hv : D.accepts v) (h0 : initial v r = 0) (eq : project v r = List.replicate d 0 ++ w) :
    ∃ u n, D.accepts u ∧ initial u r = 0 ∧ project u r = List.replicate n 0 ++ w ∧
      n < 2 * (m - 1) :=
  D.shorten_of_loops w (D.pair_loops c) hv h0 eq

/-- A certificate recognized by m total states (including the dead state)
always admits lifts with at most 2(m−1)−1 leading waits. -/
theorem bounded_waits (c : Certificate D.accepts) {w : List Tag} (hw : D.accepts w) :
    ∃ v d r, D.accepts v ∧ initial v r = 0 ∧ project v r = List.replicate d 0 ++ w ∧
      d < 2 * (m - 1) := by
  obtain ⟨v, d, r, hv, h0, eq⟩ := c.closed _ hw
  obtain ⟨u, n, hu, h, p, bd⟩ := D.shorten w c hv h0 eq
  exact ⟨u, n, r, hu, h, p, bd⟩

end Recognizer
end SmallMachine1494Symbolic
