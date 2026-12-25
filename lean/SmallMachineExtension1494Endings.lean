import SmallMachineExtension1494Spacing
import SmallMachineExtension1494Windows
import SmallMachineExtension1494Before
import SmallMachineExtension1494Mixed

/-!
# Shared endings in the two children of a 1494 pair

A mark is a B or C. If the only common endings of distinct two-bit ties
are strings of As, the three-bit probes separate all columns. This is a
conditional theorem. In fact only a final B or a B/C mismatch immediately
followed by B or AC needs to be excluded. The proof uses the actual column language, including
the preceding-column obstruction CBBA and the terminal obstruction CBB.
-/

namespace SmallMachine1494.Extensions
open SmallMachineSlow SmallMachineGrowth
open SmallMachineCopyRaw (hf scan_prefix)

/-- After a disagreement, a shared suffix must be all As. -/
def QuietEnd (u v : List State) : Prop :=
  ∀ p q s : List State, u = p ++ s → v = q ++ s → p ≠ q → ∀ a ∈ s, a = 0

/-- A hypothesis only about complete columns of real padded inputs. -/
def TwoBitEnd (n : Nat) : Prop :=
  ∀ x z, x < 2^n → z < 2^n → Agree n x z 2 →
    QuietEnd (start 1494 x n) (start 1494 z n)

/-- A weaker test on the common ending. Check the final letter, plus
the first two letters only when the preceding letters are B versus C. -/
def EndCheck (u v : List State) : Prop :=
  ∀ p q s : List State, u = p ++ s → v = q ++ s → p ≠ q →
    s.getLast? ≠ some 1 ∧
    ((p.getLast? = some 1 ∧ q.getLast? = some 2 ∨
      p.getLast? = some 2 ∧ q.getLast? = some 1) → LocalTail s)

def TwoBitBoundary (n : Nat) : Prop :=
  ∀ x z, x < 2^n → z < 2^n → Agree n x z 2 →
    EndCheck (start 1494 x n) (start 1494 z n)

theorem QuietEnd.check {u v : List State} (h : QuietEnd u v) : EndCheck u v := by
  intro p q s hu hv d
  have quiet := h p q s hu hv d
  constructor
  · intro e
    obtain ⟨w,rfl⟩ := List.getLast?_eq_some_iff.mp e
    exact (by decide : (1 : State) ≠ 0) (quiet 1 (by simp))
  · intro _
    rcases s with _ | ⟨a, _ | ⟨b,s⟩⟩ <;> simp_all [LocalTail]

private theorem last_diff {u v : List State} (len : u.length = v.length) (ne : u ≠ v) :
    ∃ p q s i j, u = p ++ i :: s ∧ v = q ++ j :: s ∧ i ≠ j := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons i u ih =>
    cases v with
    | nil => simp at len
    | cons j v =>
      by_cases h : u = v
      · subst v
        exact ⟨[], [], u, i, j, rfl, rfl, fun e => ne (by rw [e])⟩
      obtain ⟨p,q,s,a,b,e,f,d⟩ := ih (Nat.succ.inj len) h
      exact ⟨i::p, j::q, s, a, b, by rw [e]; rfl, by rw [f]; rfl, d⟩

private theorem pass (p s : List State) (b : Nat) :
    feed 1494 (p ++ s) b =
      ((feed 1494 p b).1 ++ (feed 1494 s (feed 1494 p b).2).1,
        (feed 1494 s (feed 1494 p b).2).2) := by
  induction p generalizing b with
  | nil => rfl
  | cons i p ih => simp only [List.cons_append, feed, ih]

private theorem growing (p s : List State) (b : Bit) :
    extend (p ++ s) b =
    (feed 1494 p b.val).1 ++ (feed 1494 (s ++ [0]) (feed 1494 p b.val).2).1 := by
  simp only [extend, pass, feed, List.append_assoc]

private theorem feed_residue (p : List State) (b : Bit) :
    (feed 1494 p b.val).2 = stack 1494 p b.val % 2 := by
  have small := feed_bit 1494 p b.val b.isLt
  rw [stack_step hf, Nat.mod_eq_of_lt b.isLt]
  omega

private theorem both_values (p : List State) (y : Bit) :
    ∃ b : Bit, (feed 1494 p b.val).2 = y.val := by
  induction p generalizing y with
  | nil => exact ⟨y, rfl⟩
  | cons i p ih =>
    obtain ⟨c,h⟩ := ih y
    obtain ⟨b,e⟩ := (by decide +kernel :
      ∀ i : State, ∀ c : Bit, ∃ b : Bit, out 1494 i (low b.val) = c.val) i c
    exact ⟨b, by simp only [feed, e]; exact h⟩

/-- The two final letters are complementary A/B. -/
private theorem other_final (s : List State)
    (h : (feed 1494 (s ++ [0]) 1).1.getLast? ≠ some 1) :
    ¬ (feed 1494 (s ++ [0]) 0).1.getLast? ≠ some 1 := by
  intro g
  have last (b : Bit)
      (e : (feed 1494 (s ++ [0]) b.val).1.getLast? ≠ some 1) :
      (feed 1494 s b.val).2 = 0 := by
    simp only [pass, feed, List.getLast?_concat, ne_eq, Option.some.injEq] at e
    have z : ∀ r : Bit, next 1494 0 (low r.val) ≠ 1 → r.val = 0 := by decide +kernel
    exact z ⟨_, feed_bit 1494 s b.val b.isLt⟩ e
  obtain ⟨b, e⟩ := both_values s 1
  rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) b with rfl|rfl
  · exact (by decide : (0:Nat) ≠ 1) ((last 0 g).symm.trans e)
  · exact (by decide : (0:Nat) ≠ 1) ((last 1 h).symm.trans e)

private theorem terminal (i : State) (r : Bit) :
    next 1494 i r = if out 1494 i r = 0 then 0 else ⟨(i.val+1)%3, by omega⟩ := by
  exact (by decide +kernel : ∀ a : State, ∀ d : Bit,
    next 1494 a d = if out 1494 a d = 0 then 0 else ⟨(a.val+1)%3, by omega⟩) i r

private theorem rotated {p : List State} {i : State} {b : Bit}
    (a : (feed 1494 (p ++ [i]) b.val).2 = 1) :
    (feed 1494 (p ++ [i]) b.val).1.getLast? = some ⟨(i.val+1)%3, by omega⟩ := by
  simp only [pass, feed] at a ⊢
  simp only [List.getLast?_concat, terminal, a, if_neg Nat.one_ne_zero]

private theorem reveal {p q : List State} {i j : State} (ne : i ≠ j) {b : Bit}
    (a : (feed 1494 (p ++ [i]) b.val).2 = 1)
    (d : (feed 1494 (q ++ [j]) b.val).2 = 1) :
    (feed 1494 (p ++ [i]) b.val).1 ≠ (feed 1494 (q ++ [j]) b.val).1 := by
  intro e
  have last := congrArg List.getLast? e
  rw [rotated a, rotated d, Option.some.injEq] at last
  exact ne (Fin.ext (by have := congrArg Fin.val last; simp only at this; omega))

/-- To hide the disagreement at an outgoing zero, each marked parent
letter needs incoming one, and each A needs incoming zero. -/
private theorem hide {p : List State} {i : State} {b : Bit}
    (a : (feed 1494 (p ++ [i]) b.val).2 = 0) :
    (feed 1494 p b.val).2 = (if i = 0 then 0 else 1) ∧
    (feed 1494 (p ++ [i]) b.val).1 = (feed 1494 p b.val).1 ++ [0] := by
  have cell : ∀ (i : State) (b : Bit), out 1494 i (low b.val) = 0 →
      b.val = (if i = 0 then 0 else 1) ∧ next 1494 i (low b.val) = 0 := by decide +kernel
  simp only [pass, feed] at a ⊢
  have e := cell i ⟨_, feed_bit 1494 p b.val b.isLt⟩ a
  exact ⟨e.1, by rw [e.2]⟩

private theorem lone {p : List State} {i j : State}
    (tied : Tied (p ++ [i]) (p ++ [j])) : i = j := by
  obtain ⟨t,h⟩ := hit p 0
  have e := tied t.val t.isLt
  rw [stack_append, stack_append, stack, stack, stack, stack] at e
  have k (a : State) : scan 1494 a (stack 1494 p t.val) % 8 = scan 1494 a 0 % 8 :=
    (scan_prefix 3 a _ _).mpr h
  have table : ∀ i j : State, scan 1494 i 0 % 8 = scan 1494 j 0 % 8 → i = j :=
    by decide +kernel
  exact table i j ((k i).symm.trans ((congrArg (· % 8) e).trans (k j)))

/-- The two children of a distinct tied pair cannot both pass the
boundary test. This uses no assumption about ties at other widths. -/
theorem children_force_boundary {x z n : Nat}
    (tied : Tied (start 1494 x n) (start 1494 z n))
    (ends : ∀ b : Bit, EndCheck (extend (start 1494 x n) b) (extend (start 1494 z n) b)) :
    start 1494 x n = start 1494 z n := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨p,q,s,i,j,hx,hz,d⟩ := last_diff (by rw [start_length, start_length]) ne
  rw [hx,hz] at tied ends
  have base : Tied (p ++ [i]) (q ++ [j]) := by
    apply (cancel_suffix _ _ s).mp
    simpa using tied
  have branch (r : Bit) : ∃ b : Bit,
      (feed 1494 (p ++ [i]) b.val).2 = r.val ∧
      (feed 1494 (q ++ [j]) b.val).2 = r.val := by
    obtain ⟨b,a⟩ := both_values (p ++ [i]) r
    refine ⟨b,a,?_⟩
    rw [feed_residue, ← base b.val (by omega), ← feed_residue, a]
  have check (b : Bit) (r : Nat)
      (u : (feed 1494 (p ++ [i]) b.val).2 = r)
      (v : (feed 1494 (q ++ [j]) b.val).2 = r)
      (diff : (feed 1494 (p ++ [i]) b.val).1 ≠ (feed 1494 (q ++ [j]) b.val).1) :
      let front := (feed 1494 (p ++ [i]) b.val).1
      let back := (feed 1494 (q ++ [j]) b.val).1
      let tail := (feed 1494 (s ++ [0]) r).1
      tail.getLast? ≠ some 1 ∧
        ((front.getLast? = some 1 ∧ back.getLast? = some 2 ∨
          front.getLast? = some 2 ∧ back.getLast? = some 1) → LocalTail tail) := by
    apply ends b _ _ _ _ _ diff
    · simpa only [List.append_assoc, List.singleton_append, u] using growing (p ++ [i]) s b
    · simpa only [List.append_assoc, List.singleton_append, v] using growing (q ++ [j]) s b
  obtain ⟨c,e,f⟩ := branch 1
  have tail := check c 1 e f (reveal d e f)
  obtain ⟨b,g,h⟩ := branch 0
  have same := Classical.byContradiction (fun diff => other_final s tail.1 (check b 0 g h diff).1)
  obtain ⟨hp,up⟩ := hide g
  obtain ⟨hq,uq⟩ := hide h
  rw [up,uq] at same
  have equal := List.append_cancel_right same
  have localTest := tail.2
  rw [rotated e, rotated f] at localTest
  by_cases a : i = 0
  · subst i
    have bj := Ne.symm d
    exact mixed_end (b := b) bj hz hx equal.symm (by simpa [bj] using hq) hp (by
      intro hj; subst j; exact localTest (Or.inl ⟨rfl,rfl⟩))
  by_cases a' : j = 0
  · subst j
    exact mixed_end (b := b) a hx hz equal (by simpa [a] using hp) hq (by
      intro hi; subst i; exact localTest (Or.inr ⟨rfl,rfl⟩))
  rw [if_neg a] at hp
  rw [if_neg a'] at hq
  rcases same_before_marks (b := b) a a' hx hz (Prod.ext equal (hp.trans hq.symm)) hp with eq|rfl
  · exact d eq
  · exact d (lone base)

/-- Any genuine failure has a witness among the two real children:
a two-bit tie in which the common ending trips the boundary test. -/
theorem necessary_obstruction {n x z d : Nat} (hx : x < 2^n) (hz : z < 2^n)
    (h : Agree n x z 3) (later : ¬ Agree n x z d) :
    ∃ b : Bit, Agree (n+1) (x + 2^n*b.val) (z + 2^n*b.val) 2 ∧
      ¬ EndCheck (start 1494 (x + 2^n*b.val) (n+1))
        (start 1494 (z + 2^n*b.val) (n+1)) := by
  apply Classical.byContradiction
  intro no
  have same : start 1494 x n = start 1494 z n := by
    apply children_force_boundary ((agree_iff_tied hx hz).mp h)
    intro b
    rw [← start_child hx, ← start_child hz]
    exact Classical.byContradiction fun bad => no ⟨b, h.child b, bad⟩
  exact later fun j _ t _ => future hx hz same t j

/-- This route needs only the ending condition at the next width. -/
theorem columns_of_boundary {n x z : Nat} (endings : TwoBitBoundary (n+1))
    (hx : x < 2^n) (hz : z < 2^n) (h : Agree n x z 3) :
    start 1494 x n = start 1494 z n := by
  apply children_force_boundary ((agree_iff_tied hx hz).mp h)
  intro b
  have child := endings _ _ (fits hx b) (fits hz b) (h.child b)
  rwa [start_child hx, start_child hz] at child

theorem three_of_boundary (ends : ∀ n, TwoBitBoundary n) : Sufficient 3 :=
  fun n _ _ hx hz h _ j _ t _ => future hx hz (columns_of_boundary (ends (n+1)) hx hz h) t j

theorem three_of_end (ends : ∀ n, TwoBitEnd n) : Sufficient 3 :=
  three_of_boundary fun n x z hx hz h => (ends n x z hx hz h).check

/-- Interface for a finite test. R is any cover of m-letter factors
generated from the boundary and closed under both one-cell moves.
The separation clause tests just the four probes before any extra ticks. -/
def SpacingTest (m : Nat) : Prop :=
  ∃ R : List State → Prop,
    (∀ a, a < 2^(m-1) → R (start 1494 a (m-1) ++ [0])) ∧
    (∀ w, R w → ∀ b : Bit, R (feed 1494 w b.val).1) ∧
    ∀ u v, R u → R v → u.getLast? ≠ v.getLast? →
      (∀ t < 4, stack 1494 u t = stack 1494 v t) →
      ∃ i j, LastAt u i ∧ LastAt v j ∧ i%3 ≠ j%3

/-- At any width, a shared ending of a two-bit tie is quiet if the
part before that ending is within the tested lengths. -/
theorem quiet_through {n x z : Nat} {p q s : List State}
    (hx : x < 2^n) (hz : z < 2^n) (h : Agree n x z 2)
    (xp : start 1494 x n = p ++ s) (zq : start 1494 z n = q ++ s)
    (ne : p ≠ q) (tested : ∀ m, 1 ≤ m → m ≤ p.length → SpacingTest m) :
    ∀ a ∈ s, a = 0 := by
  have len := start_length x n
  have len' := start_length z n
  rw [xp, List.length_append] at len
  rw [zq, List.length_append] at len'
  obtain ⟨l,r,d,i,j,hp,hq,diff⟩ := last_diff (by omega : p.length = q.length) ne
  let u := l ++ [i]
  let v := r ++ [j]
  have ux : start 1494 x n = u ++ (d ++ s) := by simp [xp, hp, u]
  have vz : start 1494 z n = v ++ (d ++ s) := by simp [zq, hq, v]
  let m := u.length
  have ml : 1 ≤ m := by simp [m,u]
  have mp : m ≤ p.length := by simp [m,u,hp]
  have vl : v.length = m := by
    rw [hp, List.length_append, List.length_cons] at len
    rw [hq, List.length_append, List.length_cons] at len'
    simp [m, u, v]; omega
  obtain ⟨R,base,closed,sep⟩ := tested m ml mp
  have mem {a : Nat} {w : List State} (hw : w.length = m)
      (ha : start 1494 a n = w ++ (d ++ s)) : R w := by
    have hs := factor_mem R (n := n) (i := 0) ml (by omega) base closed a
    rw [List.drop_zero, ha, ← hw, List.take_left] at hs
    exact hs
  have tie : ∀ t < 4, stack 1494 u t = stack 1494 v t := by
    intro t ht
    have e := (agree_iff_stack hx hz).mp h t ht
    rw [ux, vz, stack_append 1494 u, stack_append 1494 v] at e
    exact stack_injective _ e
  obtain ⟨a,b,ha,hb,conflict⟩ := sep u v (mem rfl ux) (mem vl vz)
    (by simpa [u,v] using diff) tie
  exact fun c hc => quiet_of_spacing ux vz ha hb conflict c (List.mem_append_right d hc)

/-- Only shorter lengths than the child width require a spacing test,
because a nonempty shared ending uses at least one position. -/
theorem end_of_spacing (n : Nat) (tested : ∀ m, 1 ≤ m → m < n → SpacingTest m) :
    TwoBitEnd n := by
  intro x z hx hz h p q s xp zq ne a ha
  have len := start_length x n
  rw [xp, List.length_append] at len
  have pos := List.length_pos_of_mem ha
  exact quiet_through hx hz h xp zq ne (fun m hm _ => tested m hm (by omega)) a ha

theorem three_of_spacing (tested : ∀ m, 1 ≤ m → SpacingTest m) : Sufficient 3 :=
  three_of_end (fun n => end_of_spacing n (fun m hm _ => tested m hm))

end SmallMachine1494.Extensions
