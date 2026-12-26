import SmallMachine1494Swap

/-!
# 1494: the minimum depth for a local discrepancy

Formalizes the shallow part of Claude's 26 December 2026 swap calculation.
At tick t the column above supplies both the next state and (from t−1)
the input bit. Three successive such observations determine the central
cell over an all-A bottom at depths below four. At depth four there are
two exceptional cases. Either forces an adjacent pair of swaps if there
is a disagreement. This is a necessary condition on cyclic words.
-/

namespace SmallMachine1494SwapDepth
open SmallMachine1494BoundaryInvariant
open SmallMachineSlow (State Bit)
open ScannerDuality (steps)
open SmallMachine1494Swap (SwapA SwapB)

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

/-- Index the observed state above and the input at this tick. -/
private def key (c : Cell) : Nat :=
  2 * (M.next c.1 (decode c)).val + (decode c).val

private def predict (h x y z : Nat) : State :=
  if y = 3 then 0
  else if y = 4 then 1
  else if y = 1 then (if x = 1 ∧ 2 ≤ h then 2 else 1)
  else if h = 2 ∧ x = 1 then 2
  else if 3 ≤ h ∧ x = 1 ∧ (z = 1 ∨ z = 4) then 2
  else if h = 4 ∧ z = 4 then 2
  else 0

/-- The center and right cells of an ambiguous 001 window or the left
and center cells of an ambiguous 010 or 013 window. Entries give
the entering state and the emitted bit. -/
private def alternatives (b c : Cell) : Prop :=
  (b = (0,0) ∧ c = (2,0)) ∨ (b = (2,1) ∧ c = (1,0))

private def rule (h x y z : Nat) (a b c : Cell) : Prop :=
  if h = 4 ∧ x = 0 ∧ y = 0 ∧ z = 1 then
    a = (0,0) ∧ alternatives b c
  else if h = 4 ∧ x = 0 ∧ y = 1 then
    alternatives a b ∧ c.1 = 0
  else b.1 = predict h x y z

private instance (h x y z : Nat) (a b c : Cell) :
    Decidable (rule h x y z a b c) := by
  unfold rule alternatives
  split
  · infer_instance
  · split <;> infer_instance

private def start (a b c d e f g : Bit) : Column := fun t =>
  (0,match t with
      | 0 => a
      | 1 => b
      | 2 => c
      | 3 => d
      | 4 => e
      | 5 => f
      | _ => g)

/-- A triple at depth h depends on h+3 bottom bits. Check all 128
seven-bit words at each depth 0,…,4, with unused bits harmless. -/
private theorem table : ∀ (h : Fin 5) (a b c d e f g : Bit),
    let w := steps up (start a b c d e f g) h.val
    rule h.val (key (w 0)) (key (w 1)) (key (w 2)) (w 0) (w 1) (w 2) := by
  decide +kernel

private theorem locality {a b : Column} {t s h : Nat}
    (same : ∀ i ≤ h, a (t+i) = b (s+i)) : steps up a h t = steps up b h s := by
  induction h generalizing t s with
  | zero => exact same 0 (by decide)
  | succ h ih =>
    have left : steps up a h t = steps up b h s :=
      ih fun i hi => same i (by omega)
    have right : steps up a h (t+1) = steps up b h (s+1) :=
      ih fun i hi => by rw [Nat.add_assoc, Nat.add_assoc]; exact same _ (by omega)
    rw [steps,steps,up,up,left,right]

private theorem local_rule {a : Column} {h : Nat} (ha : Legal a) (hh : h ≤ 4) (t : Nat) :
    let w := steps up a h
    rule h (key (w t)) (key (w (t+1))) (key (w (t+2))) (w t) (w (t+1)) (w (t+2)) := by
  let x := fun i => (a (t+i)).2
  let b := start (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
  have match_bits (j : Nat) (hj : j ≤ 6) : a (t+j) = b j := by
    refine Prod.ext (ha _) ?_
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | _+7 => omega
  have agree (i : Nat) (hi : i ≤ 2) : steps up a h (t+i) = steps up b h i := by
    apply locality
    intro j hj
    rw [Nat.add_assoc]
    exact match_bits _ (by omega)
  dsimp only
  have z : steps up a h t = steps up b h 0 := agree 0 (by decide)
  rw [z,agree 1 (by decide),agree 2 (by decide)]
  exact table ⟨h,by omega⟩ (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

private theorem same_state {u v : Cell} (k : key u = key v) (state : u.1 = v.1) :
    u = v := by
  have input : decode u = decode v := by
    have := (decode u).isLt
    have := (decode v).isLt
    unfold key at k
    apply Fin.ext
    omega
  exact Prod.ext state (by rw [← out_decode u, ← out_decode v, state, input])

private theorem cyclic_steps {a : Column} (h : Nat) (cy : Cyclic a) :
    Cyclic (steps up a h) := by
  induction h with
  | zero => exact cy
  | succ h ih =>
    obtain ⟨p,hp,e⟩ := ih
    exact ⟨p,hp,e.upward⟩

private theorem multiple {a : Column} {p : Nat} (rep : Repeats a p) (k : Nat) :
    Repeats a (p*k) := by
  induction k with
  | zero => intro t; rw [Nat.mul_zero,Nat.add_zero]
  | succ k ih => intro t; rw [Nat.mul_succ,← Nat.add_assoc,rep,ih]

private theorem common {a b : Column} (ca : Cyclic a) (cb : Cyclic b) :
    ∃ p, 0 < p ∧ Repeats a p ∧ Repeats b p := by
  obtain ⟨p,hp,r⟩ := ca
  obtain ⟨q,hq,s⟩ := cb
  exact ⟨p*q,Nat.mul_pos hp hq,multiple r q,by rw [Nat.mul_comm]; exact multiple s p⟩

private theorem keys {a b : Column} (ca : Cyclic a) (cb : Cyclic b) (eq : up a = up b)
    (t : Nat) : key (a t) = key (b t) := by
  obtain ⟨p,hp,r,s⟩ := common ca cb
  have n := congrArg Prod.fst (congrFun eq t)
  have x : decode (a (t+p-1+1)) = decode (b (t+p-1+1)) :=
    congrArg Prod.snd (congrFun eq (t+p-1))
  rw [show t+p-1+1=t+p by omega,r,s] at x
  change M.next (a t).1 (decode (a t)) = M.next (b t).1 (decode (b t)) at n
  unfold key
  rw [n,x]

variable {a b : Column} {h : Nat}

/-- For the first four columns, knowing the next column determines the
current one on any two periodic orbits, even of different lengths. -/
theorem shallow (ha : Legal a) (hb : Legal b) (ca : Cyclic a) (cb : Cyclic b)
    (hh : h < 4) (eq : up (steps up a h) = up (steps up b h)) :
    steps up a h = steps up b h := by
  have cy := cyclic_steps h ca
  have cz := cyclic_steps h cb
  have k := keys cy cz eq
  have known (t : Nat) : steps up a h (t+1) = steps up b h (t+1) := by
    have f := local_rule ha (h := h) (by omega) t
    have g := local_rule hb (h := h) (by omega) t
    simp only [rule, show h ≠ 4 by omega, false_and, if_false] at f g
    rw [k,k,k] at f
    exact same_state (k _) (f.trans g.symm)
  obtain ⟨p,hp,r,s⟩ := common cy cz
  funext t
  have e := known (t+p-1)
  rwa [show t+p-1+1 = t+p by omega,r,s] at e

private theorem pair {u v w z : Cell} (a1 : alternatives u v) (a2 : alternatives w z)
    (ne : u ≠ w ∨ v ≠ z) : SwapA u w ∧ SwapB v z := by
  rcases a1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases a2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp at ne
  · decide
  · decide
  · simp at ne

/-- At depth four any central discrepancy is in an ab pair, with a
matching cell on the outside. Periodicity lets the window cross the seam. -/
theorem four_window (ha : Legal a) (hb : Legal b) (ca : Cyclic a) (cb : Cyclic b)
    (eq : up (steps up a 4) = up (steps up b 4)) (t : Nat) :
    let c := steps up a 4
    let d := steps up b 4
    c (t+1) ≠ d (t+1) →
      (c t = d t ∧ SwapA (c (t+1)) (d (t+1)) ∧ SwapB (c (t+2)) (d (t+2))) ∨
      (SwapA (c t) (d t) ∧ SwapB (c (t+1)) (d (t+1)) ∧ c (t+2) = d (t+2)) := by
  dsimp only
  intro ne
  have k := keys (cyclic_steps 4 ca) (cyclic_steps 4 cb) eq
  have f := local_rule ha (h := 4) (by decide) t
  have g := local_rule hb (h := 4) (by decide) t
  dsimp only [rule] at f g
  rw [k,k,k] at f
  split at f
  · rename_i e
    rw [if_pos e] at g
    exact .inl ⟨f.1.trans g.1.symm, pair f.2 g.2 (.inl ne)⟩
  · rename_i e
    rw [if_neg e] at g
    split at f
    · rename_i s
      rw [if_pos s] at g
      have w := pair f.1 g.1 (.inr ne)
      exact .inr ⟨w.1,w.2,same_state (k _) (f.2.trans g.2.symm)⟩
    · rename_i s
      rw [if_neg s] at g
      exact (ne (same_state (k _) (f.trans g.symm))).elim

/-- A run beginning after an agreement at depth four is exactly ab. -/
theorem depth_four (ha : Legal a) (hb : Legal b) (ca : Cyclic a) (cb : Cyclic b)
    (eq : up (steps up a 4) = up (steps up b 4)) (t : Nat) :
    let c := steps up a 4
    let d := steps up b 4
    c t = d t → c (t+1) ≠ d (t+1) →
      SwapA (c (t+1)) (d (t+1)) ∧ SwapB (c (t+2)) (d (t+2)) ∧ c (t+3) = d (t+3) := by
  intro c d pre diff
  have w := four_window ha hb ca cb eq
  rcases w t diff with ⟨_,a1,b1⟩ | ⟨a0,_⟩
  · rcases w (t+1) b1.ne with ⟨e,_⟩ | ⟨_,_,e⟩
    · exact (diff e).elim
    exact ⟨a1,b1,e⟩
  exact (a0.ne pre).elim

end SmallMachine1494SwapDepth
