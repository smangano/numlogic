import SmallMachineRankCore

/-!
# Independent tape heads and bounded rewards

A transition consumes a bit on at least one tape and earns zero or one.
For example, the state may include a finite parser that marks occurrences
of a word on the second tape. The bound is local to one fixed first tape.
-/

namespace SmallMachineRank.Heads
open SmallMachineU.EnvelopeLower

structure Reader (q : Nat) where
  init : Fin q
  final : Fin q → Prop
  move : Fin q → Option Bool → Option Bool → Bool → Fin q → Prop

variable {q : Nat} {D : Reader q}

/-- Tapes are read in list order. `none` leaves the corresponding head still. -/
inductive Path (D : Reader q) :
    Fin q → List Bool → List Bool → Nat → Fin q → Prop where
  | nil (s : Fin q) : Path D s [] [] 0 s
  | step {s u t : Fin q} {a b : Option Bool} {w : Bool}
      {x y : List Bool} {v : Nat}
      (moves : a ≠ none ∨ b ≠ none) (edge : D.move s a b w u)
      (tail : Path D u x y v t) :
      Path D s (a.toList ++ x) (b.toList ++ y) (w.toNat + v) t

def Accepts (D : Reader q) (x y : List Bool) (v : Nat) : Prop :=
  ∃ t, D.final t ∧ Path D D.init x y v t

def Rational (R : Rel) : Prop :=
  ∃ q, ∃ D : Reader q, ∀ x y, 0 < x → 0 < y →
    (R x y ↔ ∃ v, Accepts D (bits x) (bits y) v)

/-- All second tapes are considered, so any required canonical spelling
test on that tape must be part of the control. -/
def BoundedFrom (D : Reader q) (s : Fin q) (x : List Bool) : Prop :=
  ∃ B, ∀ t, D.final t → ∀ y v, Path D s x y v t → v ≤ B

def Bounded (D : Reader q) (x : List Bool) : Prop := BoundedFrom D D.init x

variable {s u t : Fin q} {x y : List Bool} {v : Nat}

theorem append {x' y' : List Bool} {v' : Nat}
    (left : Path D s x y v u) (right : Path D u x' y' v' t) :
    Path D s (x ++ x') (y ++ y') (v + v') t := by
  induction left with
  | nil => simpa using right
  | step moves edge _ ih =>
    simpa only [List.append_assoc, Nat.add_assoc] using
      Path.step moves edge (ih right)

theorem pump {z : List Bool} {w : Nat} (loop : Path D s [] z w s)
    (path : Path D s x y v t) (n : Nat) :
    ∃ y', Path D s x y' (n*w+v) t := by
  induction n with
  | zero => exact ⟨y, by simpa using path⟩
  | succ n ih =>
    obtain ⟨y', tail⟩ := ih
    refine ⟨z ++ y', ?_⟩
    rw [Nat.succ_mul, Nat.add_comm (n*w), Nat.add_assoc]
    exact append loop tail

theorem no_positive_loop (bound : BoundedFrom D s x)
    (done : D.final t) (path : Path D s x y v t)
    {z : List Bool} {w : Nat} (loop : Path D s [] z w s) : w = 0 := by
  obtain ⟨B, h⟩ := bound
  obtain ⟨y', p⟩ := pump loop path (B+1)
  have := h _ done _ _ p
  apply Classical.byContradiction
  intro nz
  have := Nat.le_mul_of_pos_right (B+1) (show 0 < w by omega)
  omega

/-- No loop earning a positive amount on the second tape alone can be
inserted into a successful run on the specified first tape. -/
def Clean (D : Reader q) (s : Fin q) (x : List Bool) : Prop :=
  ∀ a b, x = a ++ b → ∀ u t, D.final t → ∀ y z w i j k,
    Path D s a y i u → Path D u [] z j u → Path D u b w k t → j = 0

theorem clean_of_bounded (bound : BoundedFrom D s x) : Clean D s x := by
  intro a b eq u t done y z w i j k left loop right
  subst x
  have tail : BoundedFrom D u b := by
    obtain ⟨B,h⟩ := bound
    exact ⟨B,fun t f y v p => Nat.le_trans (Nat.le_add_left _ _)
      (h t f _ _ (append left p))⟩
  exact no_positive_loop tail done right loop

private theorem next_clean {a b : Option Bool} {w : Bool}
    (moves : a ≠ none ∨ b ≠ none) (edge : D.move s a b w u)
    (clean : Clean D s (a.toList ++ x)) : Clean D u x := by
  intro i j eq p t done y z h r v n left loop right
  exact clean (a.toList ++ i) j (by rw [eq,List.append_assoc])
    p t done _ z h _ v n (.step moves edge left) loop right

/-- A deleted state can reach the current state on the second tape alone
while earning a positive amount. This prevents a revisit before the next
first-tape symbol on any bounded accepting path. -/
private def Spent (D : Reader q) (s : Fin q) (free : List (Fin q)) : Prop :=
  ∀ p, p ∉ free → ∃ z w, 0 < w ∧ Path D p [] z w s

private theorem remaining (path : Path D s x y v t) (done : D.final t)
    (bound : Clean D s x) (free : List (Fin q)) (spent : Spent D s free) :
    v < q*x.length + free.length := by
  have fresh (a b : Fin q) (i j : List Bool) (r : Nat)
      (p : Path D a i j r b) (f : D.final b)
      (h : Clean D a i) (l : List (Fin q)) (sp : Spent D a l) : a ∈ l := by
    apply Classical.byContradiction
    intro missing
    obtain ⟨z,w,pos,loop⟩ := sp a missing
    have := h [] i rfl a b f [] z j 0 w r (.nil a) loop p
    omega
  induction path generalizing free with
  | nil a =>
    have mem := fresh a a [] [] 0 (.nil a) done bound free spent
    have := List.length_pos_of_mem mem
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
    exact this
  | @step s u t a b w x y v moves edge tail ih =>
    have mem := fresh _ _ _ _ _ (.step moves edge tail) done bound free spent
    have pos := List.length_pos_of_mem mem
    have next := next_clean moves edge bound
    cases a with
    | some bit =>
      have shorter := ih done next (List.finRange q)
        (fun p h => False.elim (h (List.mem_finRange p)))
      rw [List.length_finRange] at shorter
      change w.toNat + v < q*(x.length+1) + free.length
      rw [Nat.mul_succ]
      have unit : w.toNat ≤ 1 := by cases w <;> decide
      omega
    | none =>
      have one : Path D s [] b.toList w.toNat u := by
        simpa using Path.step moves edge (.nil u)
      have extend (a : Fin q) (h : a ∉ free) :
          ∃ z r, 0 < r ∧ Path D a [] z r u := by
        obtain ⟨z,r,positive,p⟩ := spent a h
        exact ⟨_,_,Nat.add_pos_left positive _, append p one⟩
      cases w with
      | false =>
        simpa using ih done next free extend
      | true =>
        have sp : Spent D u (free.erase s) := by
          intro a h
          by_cases eq : a = s
          · subst a
            exact ⟨_,_,by decide,one⟩
          · exact extend a (fun ha => h ((List.mem_erase_of_ne eq).mpr ha))
        have shorter := ih done next _ sp
        rw [List.length_erase_of_mem mem] at shorter
        change 1 + v < q*x.length + free.length
        omega

theorem bounded_iff_clean : BoundedFrom D s x ↔ Clean D s x := by
  refine ⟨clean_of_bounded, fun h => ⟨q*x.length+q,?_⟩⟩
  intro t done y v path
  have b := remaining path done h (List.finRange q)
    (fun p n => False.elim (n (List.mem_finRange p)))
  rw [List.length_finRange] at b
  exact Nat.le_of_lt b

/-- Even when the bound on a section depends arbitrarily on its first
tape, a finite bound implies this uniform linear one. -/
theorem linear_bound (bound : Bounded D x) (acc : Accepts D x y v) :
    v < q*(x.length+1) := by
  obtain ⟨t,done,path⟩ := acc
  have h := remaining path done (clean_of_bounded bound) (List.finRange q)
    (fun p n => False.elim (n (List.mem_finRange p)))
  rwa [List.length_finRange, ← Nat.mul_succ] at h

private theorem retarget {E : Reader q} (same : D.move = E.move)
    (path : Path D s x y v t) : Path E s x y v t := by
  induction path with
  | nil => exact .nil _
  | step moves edge _ ih =>
    rw [same] at edge
    exact .step moves edge ih

private theorem prefix_bound {x' y' : List Bool} {v' : Nat}
    (bound : BoundedFrom D s (x ++ x'))
    (left : Path D s x y v u) (right : Path D u x' y' v' t) (done : D.final t) :
    v < q*(x.length+1) := by
  let E : Reader q := { D with init := s, final := fun a => a = u }
  have b : Bounded E x := by
    obtain ⟨B,h⟩ := bound
    refine ⟨B, ?_⟩
    intro a eq z r p
    change a = u at eq
    subst a
    have p' : Path D s x z r u := retarget (D := E) (E := D) rfl p
    exact Nat.le_trans (Nat.le_add_right _ _) (h t done _ _ (append p' right))
  exact linear_bound b (y := y) ⟨u, rfl, retarget (D := D) (E := E) rfl left⟩

theorem split_first {bit : Bool} {rest : List Bool}
    (path : Path D s x y v t) (eq : x = bit :: rest) :
    ∃ u z z' r r', v = r+r' ∧ Path D s [bit] z r u ∧ Path D u rest z' r' t := by
  induction path with
  | nil => contradiction
  | @step s u t a b w x y v moves edge tail ih =>
    cases a with
    | some a =>
      change a :: x = bit :: rest at eq
      cases eq
      refine ⟨u,b.toList,y,w.toNat,v,rfl,?_,tail⟩
      simpa using Path.step moves edge (.nil u)
    | none =>
      obtain ⟨a,z,z',r,r',h,p,p'⟩ := ih eq
      exact ⟨a,_,z',_,r',by rw [h,← Nat.add_assoc],Path.step moves edge p,p'⟩

theorem split_tape {x₁ x₂ : List Bool} (path : Path D s x y v t)
    (eq : x = x₁ ++ x₂) :
    ∃ u y₁ y₂ r r', y = y₁ ++ y₂ ∧ v = r+r' ∧
      Path D s x₁ y₁ r u ∧ Path D u x₂ y₂ r' t := by
  induction path generalizing x₁ with
  | nil a =>
    cases x₁ with
    | nil =>
      simp at eq
      subst x₂
      exact ⟨a,[],[],0,0,rfl,rfl,.nil a,.nil a⟩
    | cons => contradiction
  | @step s u t a b w x y v moves edge tail ih =>
    cases x₁ with
    | nil =>
      rw [List.nil_append] at eq
      subst x₂
      exact ⟨s,[],_,0,_,rfl,(Nat.zero_add _).symm,.nil s,.step moves edge tail⟩
    | cons c l =>
      cases a with
      | none =>
        obtain ⟨p,z,z',r,r',hy,hv,left,right⟩ := ih eq
        exact ⟨p,b.toList ++ z,z',w.toNat+r,r',by rw [hy,List.append_assoc],
          by rw [hv,Nat.add_assoc],.step moves edge left,right⟩
      | some a =>
        change a :: x = c :: (l ++ x₂) at eq
        obtain ⟨rfl,h⟩ := List.cons.inj eq
        obtain ⟨p,z,z',r,r',hy,hv,left,right⟩ := ih h
        exact ⟨p,b.toList ++ z,z',w.toNat+r,r',by rw [hy,List.append_assoc],
          by rw [hv,Nat.add_assoc],.step moves edge left,right⟩

private def swap (D : Reader q) : Reader q :=
  {D with move := fun s a b w t => D.move s b a w t}

private theorem swap_path (path : Path D s x y v t) : Path (swap D) s y x v t := by
  induction path with
  | nil => exact .nil _
  | step moves edge _ ih => exact .step moves.symm edge ih

theorem split_output {y₁ y₂ : List Bool} (path : Path D s x y v t)
    (eq : y = y₁ ++ y₂) :
    ∃ u x₁ x₂ r r', x = x₁ ++ x₂ ∧ v = r+r' ∧
      Path D s x₁ y₁ r u ∧ Path D u x₂ y₂ r' t := by
  obtain ⟨a,l,h,r,r',e,ev,left,right⟩ := split_tape (swap_path path) eq
  exact ⟨a,l,h,r,r',e,ev,swap_path left,swap_path right⟩

/-- A one-tape reader, specified by its finite transition and terminal
weight tables. A bit transition has weight below 2q and the terminal
weight is below q. Maximizing over these runs is a max-plus evaluation. -/
inductive Score (D : Reader q) : Fin q → List Bool → Nat → Prop where
  | stop {s t : Fin q} {y : List Bool} {v : Nat}
      (small : v < q) (done : D.final t) (path : Path D s [] y v t) :
      Score D s [] v
  | read {s u : Fin q} {a : Bool} {x y : List Bool} {w v : Nat}
      (small : w < 2*q) (edge : Path D s [a] y w u) (tail : Score D u x v) :
      Score D s (a::x) (w+v)

theorem score_sound (score : Score D s x v) :
    ∃ y t, D.final t ∧ Path D s x y v t := by
  induction score with
  | stop _ done path => exact ⟨_,_,done,path⟩
  | read _ edge _ ih =>
    obtain ⟨y,t,done,p⟩ := ih
    exact ⟨_,_,done,append edge p⟩

theorem score_complete (bound : BoundedFrom D s x) (done : D.final t)
    (path : Path D s x y v t) : Score D s x v := by
  induction x generalizing s v y with
  | nil =>
    have h := remaining path done (clean_of_bounded bound) (List.finRange q)
      (fun p n => False.elim (n (List.mem_finRange p)))
    simp only [List.length_finRange, List.length_nil, Nat.mul_zero, Nat.zero_add] at h
    exact .stop h done path
  | cons a x ih =>
    obtain ⟨u,z,z',r,r',e,left,right⟩ := split_first path rfl
    have h := prefix_bound bound left right done
    change r < q*2 at h
    rw [Nat.mul_comm] at h
    have suffix : BoundedFrom D u x := by
      obtain ⟨B,hB⟩ := bound
      exact ⟨B,fun a f w i p => Nat.le_trans (Nat.le_add_left _ _)
        (hB a f _ _ (append left p))⟩
    rw [e]
    exact .read h left (ih suffix right)

/-- On a bounded section, the finite one-tape tables realize the entire
set of attainable rewards, including the maximum whenever nonempty. -/
theorem collapse (bound : Bounded D x) (v : Nat) :
    Score D D.init x v ↔ ∃ y, Accepts D x y v := by
  constructor
  · exact score_sound
  · rintro ⟨y,t,done,p⟩
    exact score_complete bound done p

end SmallMachineRank.Heads
