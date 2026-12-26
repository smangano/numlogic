import SmallMachine20358Cut
import SmallMachine20358Words

/-!
# The other input bit on 20358

Strip the longest common ending. On the input bit giving zero at this
cut, the three possible last letters map to three different letters.
We can thus locate the cut from that child alone. Reconstructing its
parent prefixes also gives a test on the opposite child. This is a
necessary condition for a collision, with no bound on the width.
-/

namespace SmallMachine20358
open SmallMachineSlow SmallMachineGrowth

/-- At the cut, retain only two of the constraints on a real history. -/
def Allowed (p : List State) : Prop :=
  ∀ l r, p ≠ l ++ 2 :: 2 :: r ∧ p ≠ l ++ 2 :: 1 :: 0 :: r

def other (b : Bit) : Bit := ⟨1 - b.val, by omega⟩

/-- A possible pair of predecessors for the trimmed child words.
The responses of their opposite branches must match to m low bits. -/
def Compatible (u v : List State) (m : Nat) : Prop :=
  (∀ l, u ≠ l ++ [2,1,1]) ∧ (∀ l, v ≠ l ++ [2,1,1]) ∧
  ∃ (p q : List State) (b : Bit), Allowed p ∧ Allowed q ∧
    feed 20358 p b.val = (u,0) ∧ feed 20358 q b.val = (v,0) ∧
    ∀ t < 2, stack 20358 (feed 20358 p (other b).val).1 t % 2^m =
             stack 20358 (feed 20358 q (other b).val).1 t % 2^m

/-- The child words are real, tied on one bit, and trimmed at their
last difference. The predecessor search can admit spurious histories. -/
def Obstruction (width m : Nat) : Prop :=
  ∃ x z, x < 2^width ∧ z < 2^width ∧ Agree width x z 1 ∧
  ∃ u v s : List State, start 20358 x width = u ++ s ∧
    start 20358 z width = v ++ s ∧ u.getLast? ≠ v.getLast? ∧ Compatible u v m

-- The width and list identities follow the earlier 1494 extension argument.
theorem fits {n x : Nat} (hx : x < 2^n) (b : Bit) :
    x + 2^n*b.val < 2^(n+1) := by
  rw [Nat.pow_succ]
  rcases (by decide : ∀ b : Bit, b.val = 0 ∨ b.val = 1) b with h|h <;>
    rw [h] <;> omega

private theorem child_test (n x j t : Nat) (b : Bit) :
    run 20358 (x + 2^n*b.val + 2^(n+1)*t) (n+1+j) =
    run 20358 (x + 2^n*(b.val+2*t)) (n+(j+1)) := by
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_add (2^n) b.val, Nat.add_assoc,
    Nat.add_assoc n, Nat.add_comm 1 j]

/-- The two high-bit choices at one width lead to tests at the next width. -/
theorem Agree.child {n x z k : Nat} (h : Agree n x z (k+1)) (b : Bit) :
    Agree (n+1) (x + 2^n*b.val) (z + 2^n*b.val) k := by
  intro j hj t ht
  rw [child_test, child_test]
  exact h (j+1) (by omega) _ (by rw [Nat.pow_succ]; omega)

private theorem start_mod (x n : Nat) :
    start 20358 (x % 2^n) n = start 20358 x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h : start 20358 (x % 2^(n+1)) n = start 20358 x n := by
      rw [← ih (x % 2^(n+1)), Nat.pow_succ, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _), ih]
    rw [start, h, start, Nat.pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]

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
    feed 20358 (p ++ s) b =
      ((feed 20358 p b).1 ++ (feed 20358 s (feed 20358 p b).2).1,
        (feed 20358 s (feed 20358 p b).2).2) := by
  induction p generalizing b with
  | nil => rfl
  | cons i p ih => simp only [List.cons_append, feed, ih]

private theorem both_values (p : List State) (y : Bit) :
    ∃ b : Bit, (feed 20358 p b.val).2 = y.val := by
  induction p generalizing y with
  | nil => exact ⟨y, rfl⟩
  | cons i p ih =>
    obtain ⟨c,h⟩ := ih y
    obtain ⟨b,e⟩ := (by decide +kernel :
      ∀ i : State, ∀ c : Bit, ∃ b : Bit, out 20358 i (low b.val) = c.val) i c
    exact ⟨b, by simp only [feed, e]; exact h⟩

private theorem length_start (x n : Nat) : (start 20358 x n).length = n := by
  have len (p : List State) (b : Nat) : (feed 20358 p b).1.length = p.length := by
    induction p generalizing b with
    | nil => rfl
    | cons a p ih => simp only [feed, List.length_cons, ih]
  induction n with
  | zero => rfl
  | succ n ih => simp only [start, List.length_append, len, List.length_singleton, ih]

private theorem child_at_cut {x n : Nat} {p s : List State} (hx : x < 2^n)
    (hp : start 20358 x n = p ++ s) (b : Bit) (e : (feed 20358 p b.val).2 = 0) :
    start 20358 (x + 2^n*b.val) (n+1) =
      (feed 20358 p b.val).1 ++ (feed 20358 (s ++ [0]) 0).1 := by
  have h : start 20358 (x + 2^n*b.val) n = start 20358 x n := by
    rw [← start_mod (x + _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  rw [start, h, hp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx,
    Nat.zero_add, Nat.mod_eq_of_lt b.isLt]
  simp only [pass, e, feed, List.append_assoc]

private theorem allowed_prefix {x n : Nat} {p s : List State}
    (hp : start 20358 x n = p ++ s) : Allowed p := by
  intro l r
  obtain ⟨cc,cba⟩ := column_forbidden x n l (r ++ s)
  exact ⟨fun e => cc (by simp [hp,e]), fun e => cba (by simp [hp,e])⟩

/-- With a zero *outgoing* bit the letter map is A → A, B → C, C → B. -/
private theorem zero_preserves_difference {p q : List State} {i j : State}
    (d : i ≠ j) (b : Bit) (hp : (feed 20358 (p ++ [i]) b.val).2 = 0)
    (hq : (feed 20358 (q ++ [j]) b.val).2 = 0) :
    (feed 20358 (p ++ [i]) b.val).1.getLast? ≠
    (feed 20358 (q ++ [j]) b.val).1.getLast? := by
  have perm : ∀ (i j : State) (r t : Bit), out 20358 i r = 0 → out 20358 j t = 0 →
      next 20358 i r = next 20358 j t → i = j := by decide +kernel
  simp only [pass, feed, List.getLast?_concat, ne_eq, Option.some.injEq] at hp hq ⊢
  exact fun e => d (perm i j _ _ hp hq e)

private theorem branch {p q : List State}
    (h : ∀ t < 4, stack 20358 p t = stack 20358 q t) (b : Bit) :
    (feed 20358 p b.val).2 = (feed 20358 q b.val).2 ∧
    ∀ t < 2, stack 20358 (feed 20358 p b.val).1 t =
             stack 20358 (feed 20358 q b.val).1 t := by
  have split (t : Nat) (ht : t < 2) := h (b.val + 2*t) (by omega)
  simp only [stack_push copyFlip.flushes, Nat.mod_eq_of_lt b.isLt,
    Nat.div_eq_of_lt b.isLt, Nat.zero_add] at split
  have := feed_bit 20358 p b.val b.isLt
  have := feed_bit 20358 q b.val b.isLt
  have e := split 0 (by decide)
  exact ⟨by omega, fun t ht => by have := split t ht; omega⟩

/-- Every two-bit tie between distinct columns gives a surviving pair
at the next width, however many low bits the sibling test reads. -/
theorem necessary {n x z : Nat} (hx : x < 2^n) (hz : z < 2^n)
    (h : Agree n x z 2) (hne : start 20358 x n ≠ start 20358 z n) (m : Nat) :
    Obstruction (n+1) m := by
  obtain ⟨p,q,s,i,j,ep,eq,d⟩ := last_diff
    ((length_start x n).trans (length_start z n).symm) hne
  let P := p ++ [i]
  let Q := q ++ [j]
  have xp : start 20358 x n = P ++ s := by simp [P,ep]
  have zq : start 20358 z n = Q ++ s := by simp [Q,eq]
  have same (t : Nat) (ht : t < 4) : stack 20358 P t = stack 20358 Q t := by
    have e := (agree_iff_stack hx hz).mp h t ht
    rw [xp, zq, stack_append 20358 P, stack_append 20358 Q] at e
    exact stack_injective s e
  obtain ⟨b,hp⟩ := both_values P 0
  have hq := (branch same b).1.symm.trans hp
  refine ⟨_, _, fits hx b, fits hz b, h.child b, _, _, _,
    child_at_cut hx xp b hp, child_at_cut hz zq b hq,
    zero_preserves_difference d b hp hq, no_cbb_zero xp b hp, no_cbb_zero zq b hq,
    P, Q, b, allowed_prefix xp, allowed_prefix zq, Prod.ext rfl hp, Prod.ext rfl hq, ?_⟩
  intro t ht
  rw [(branch same (other b)).2 t ht]

/-- It is enough to exclude the obstruction at some precision for
each width. No uniform precision bound is assumed. -/
theorem sufficient_of_exclusion
    (excluded : ∀ n, ∃ m, ¬ Obstruction (n+1) m) : Sufficient 2 := by
  apply (sufficient_iff_stack_eq 2).mpr
  intro n x z hx hz obs
  obtain ⟨m,hm⟩ := excluded n
  have eq : start 20358 x n = start 20358 z n := by
    apply Classical.byContradiction
    intro ne
    exact hm (necessary hx hz ((agree_iff_stack hx hz).mpr obs) ne m)
  rw [eq]

end SmallMachine20358
