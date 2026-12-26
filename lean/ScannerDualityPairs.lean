import ScannerDuality
import SmallMachine315Projection
import SmallMachine321Runs

/-!
# Why periodic columns of 315 and 321 consist of pairs

We use the existing low-digit obstruction for 315 and zero-run contraction
for 321. Neither integer cycle classification is imported. The last three
letters in any positive periodic column are A, B or C, A (with the choice
only in the middle). Removing the last two commutes with a step on these
orbits, so the assertion can be repeated on a strictly shorter cycle word.
-/

namespace ScannerDuality

theorem Scanner.read_suffix {n : Nat} (M : Scanner n) (w : List (Fin n)) (x t : Nat) :
    ∃ v, M.read w x t = v ++ M.read [] (M.stack w x) t ∧
      M.stack v (x / 2^t) = M.stack w x / 2^t := by
  induction w generalizing x with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons q w ih =>
    obtain ⟨s,e,hs⟩ := M.read_cons q w x t
    obtain ⟨v,h,hv⟩ := ih (M.scan q x)
    exact ⟨s :: v, by rw [e,h]; rfl, by rw [Scanner.stack,hs,hv]; rfl⟩

theorem Periodic.advance {α : Type} {f : α → α} {a : α}
    (h : Periodic f a) (t : Nat) : Periodic f (steps f a t) := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨p,hp, by rw [← steps_add, Nat.add_comm t, steps_add, e]⟩

theorem Periodic.next {α : Type} {f : α → α} {a : α}
    (h : Periodic f a) : Periodic f (f a) := h.advance 1

theorem Periodic.before {α : Type} {f : α → α} {a : α}
    (h : Periodic f a) (t : Nat) : ∃ b, Periodic f b ∧ steps f b t = a := by
  obtain ⟨p,hp,e⟩ := h
  have h' : Periodic f a := ⟨p,hp,e⟩
  refine ⟨_,h'.advance (t*p-t), ?_⟩
  rw [← steps_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_right t hp), steps_mul e]

namespace Pairs
open SmallMachineSlow (low)
open Scanner

abbrev Letter := Fin 3
abbrev Word := List Letter
abbrev A : Letter := 0
abbrev B : Letter := 1
abbrev C : Letter := 2

/-- true selects the more restrictive table 315, false selects 321. -/
def machine : Bool → Scanner 3
  | true => ofCode 315 (by decide +kernel)
  | false => ofCode 321 (by decide +kernel)

def sym (b : Bool) : Letter := if b then C else B

def tail : List Bool → Word
  | [] => []
  | b :: u => sym b :: A :: tail u

def word (u : List Bool) : Word := A :: tail u

theorem word_snoc (u : List Bool) (b : Bool) :
    word (u ++ [b]) = word u ++ [sym b,A] := by
  unfold word
  suffices h : tail (u ++ [b]) = tail u ++ [sym b,A] by rw [h]; rfl
  induction u <;> simp_all [tail]

theorem word_length (u : List Bool) : (word u).length = 2*u.length+1 := by
  have aux : (tail u).length = 2*u.length := by
    induction u with
    | nil => rfl
    | cons b u ih => simp only [tail, List.length_cons, ih]; omega
  simp [word, aux]

theorem word_injective {u v : List Bool} (h : word u = word v) : u = v := by
  have e : tail u = tail v := (List.cons.inj h).2
  clear h
  induction u generalizing v with
  | nil => cases v <;> simp_all [tail]
  | cons b u ih =>
    cases v with
    | nil => simp [tail] at e
    | cons d v =>
      simp only [tail, List.cons.injEq, true_and] at e
      have same : ∀ i j, sym i = sym j → i = j := by decide
      rw [same _ _ e.1, ih e.2]

variable (k : Bool)

theorem fixed_A : (machine k).psi [A] = [A] := by cases k <;> decide +kernel
theorem row_A : (machine k).row [A] = 0 := by cases k <;> decide +kernel
theorem noisy : (machine k).scan A 0 ≠ 0 := by cases k <;> decide +kernel

theorem row_zero_iff {w : Word} (h : Periodic (machine k).psi w) :
    (machine k).row w = 0 ↔ w = [A] :=
  ⟨fun e => (machine k).periodic_injective h ⟨1,by decide,fixed_A k⟩ (e.trans (row_A k).symm),
   fun e => by rw [e, row_A]⟩

private theorem off_four_321 {x : Nat} (h : Periodic (machine false).tick x)
    (pos : 0 < x) : x % 4 ≠ 0 := by
  obtain ⟨p,hp,e⟩ := h
  have dec (t : Nat) :
      SmallMachine321.longest (steps (machine false).tick x t) ≤
        max (SmallMachine321.longest x - t) 1 := by
    induction t with
    | zero => simp [steps]; omega
    | succ t ih =>
      rw [steps]
      apply Nat.le_trans (SmallMachine321.contraction _)
      omega
  have small := dec (SmallMachine321.longest x * p)
  rw [steps_mul e] at small
  have := Nat.le_mul_of_pos_right (SmallMachine321.longest x) hp
  intro bad
  have big := SmallMachine321.double_zero (x/4) (by omega)
  rw [show 4*(x/4) = x by omega] at big
  omega

/-- Only the lowest digit is needed. We never assume any list of
periodic points, nor a period bound. -/
theorem off_four {w : Word} (h : Periodic (machine k).psi w) (ne : w ≠ [A]) :
    (machine k).row w % 4 ≠ 0 := by
  have pos := Nat.pos_of_ne_zero (mt (row_zero_iff k h).mp ne)
  obtain ⟨p,hp,e⟩ := h
  have ret := (machine k).row_steps w p
  rw [e] at ret
  cases k with
  | false => exact off_four_321 ⟨p,hp,ret.symm⟩ pos
  | true =>
    unfold machine at ret
    rw [run_code] at ret
    exact SmallMachine315.Periodic.nonzero_digit ⟨p,hp,ret.symm⟩ pos

/-- A nonzero pair of bits sends A back to A. -/
private theorem two_cells (b c : Fin 2) (h : b ≠ 0 ∨ c ≠ 0) :
    ∃ d, (machine k).feed ((machine k).feed [A] b) c = [A,sym d,A] := by
  have check : ∀ j i l, i ≠ 0 ∨ l ≠ 0 →
      ∃ d, (machine j).feed ((machine j).feed [A] i) l = [A,sym d,A] := by decide +kernel
  exact check k b c h

private theorem strip_keep (v z : Word) :
    (machine k).strip (v ++ A :: z) = (machine k).strip v ++ A :: z := by
  simp [strip, List.dropWhile_append, noisy k]

def Ending (w : Word) := ∃ v b, w = v ++ [A,sym b,A]

theorem ending {w : Word} (h : Periodic (machine k).psi w) (ne : w ≠ [A]) :
    Ending w := by
  obtain ⟨v,hv,e⟩ := h.before 3
  have vn : v ≠ [A] := by
    intro ev
    subst v
    rw [show steps (machine k).psi [A] 3 = [A] by
      exact steps_mul (p := 1) (a := [A]) (f := (machine k).psi) (fixed_A k) 3] at e
    exact ne e.symm
  have good := off_four k hv vn
  let x := (machine k).row v
  have bits : low x ≠ 0 ∨ low (x/2) ≠ 0 := by
    change x % 4 ≠ 0 at good
    by_cases h0 : low x = 0
    · right
      intro h1
      have l0 : x%2 = 0 := congrArg Fin.val h0
      have l1 : x/2%2 = 0 := congrArg Fin.val h1
      omega
    · exact Or.inl h0
  obtain ⟨b,hb⟩ := two_cells k _ _ bits
  obtain ⟨u,hu,_⟩ := (machine k).read_suffix v 0 3
  have last : (machine k).read [] ((machine k).stack v 0) 3 = [A,sym b,A] := by
    rw [Scanner.read, feed, Scanner.read, Scanner.read, Scanner.read]
    change (machine k).feed ((machine k).feed [(machine k).start] (low x)) (low (x/2)) = _
    rw [show (machine k).start = A by cases k <;> rfl]
    exact hb
  refine ⟨(machine k).strip u,b,?_⟩
  rw [← e, (machine k).read_pos v 2, hu, last, strip_keep]

/-- Remove the rightmost pair of letters. -/
def chop (w : Word) : Word := (w.reverse.drop 2).reverse

theorem chop_append (v : Word) (a b : Letter) : chop (v ++ [a,b]) = v := by
  simp [chop, List.drop_succ_cons]

private theorem split_feed (v : Word) (d : Fin 2) (a b : Letter) :
    ∃ z s t, (machine k).feed (v ++ [a,b]) d = z ++ [s,t,A] ∧
      (machine k).feed v d = z ++ [A] := by
  induction v generalizing d with
  | nil =>
    refine ⟨[],(machine k).next a d,(machine k).next b ((machine k).out a d),?_⟩
    cases k <;> exact ⟨rfl,rfl⟩
  | cons q v ih =>
    obtain ⟨z,s,t,h,g⟩ := ih ((machine k).out q d)
    exact ⟨(machine k).next q d :: z,s,t,by rw [List.cons_append,feed,h]; rfl,
      by rw [feed,g]; rfl⟩

/-- The third letter from the right survives the trim and must be A.
Consequently the shortened step ends in the same A as the full step. -/
private theorem chop_step_aux (v : Word) (a b : Letter)
    (good : Ending ((machine k).psi (v ++ [a,b]))) :
    chop ((machine k).psi (v ++ [a,b])) = (machine k).psi v := by
  obtain ⟨z,s,t,h,g⟩ := split_feed k v 0 a b
  obtain ⟨l,c,e⟩ := good
  unfold psi at e ⊢
  rw [h] at e
  have suf : (machine k).strip (z ++ [s,t,A]) <:+ z ++ [s,t,A] :=
    List.dropWhile_suffix _
  obtain ⟨u,hu⟩ := suf
  rw [e, ← List.append_assoc] at hu
  have eq : [A,sym c,A] = [s,t,A] := List.append_inj_right' hu rfl
  rw [← (List.cons.inj eq).1] at h
  rw [h,g,strip_keep,strip_keep]
  simpa using chop_append ((machine k).strip z ++ [A]) t A

private theorem never_A {w : Word} (h : Periodic (machine k).psi w) (ne : w ≠ [A])
    (t : Nat) : steps (machine k).psi w t ≠ [A] := by
  intro e
  obtain ⟨p,hp,eq⟩ := h
  have ret := steps_mul eq t
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right t hp)
  rw [hm, steps_add, e] at ret
  apply ne
  rw [← ret]
  simpa using steps_mul (p := 1) (a := [A]) (f := (machine k).psi) (fixed_A k) m

theorem chop_step {w : Word} (h : Periodic (machine k).psi w) (ne : w ≠ [A]) :
    chop ((machine k).psi w) = (machine k).psi (chop w) := by
  have next : (machine k).psi w ≠ [A] := never_A k h ne 1
  have good := ending k h.next next
  obtain ⟨z,c,rfl⟩ := ending k h ne
  rw [show z ++ [A,sym c,A] = (z ++ [A]) ++ [sym c,A] by simp, chop_append]
  exact chop_step_aux k _ _ _ (by simpa using good)

theorem periodic_chop {w : Word} (h : Periodic (machine k).psi w) (ne : w ≠ [A]) :
    Periodic (machine k).psi (chop w) := by
  have commute (t : Nat) :
      chop (steps (machine k).psi w t) = steps (machine k).psi (chop w) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have diff := never_A k h ne t
      rw [steps, chop_step k (h.advance t) diff, ih, steps]
  obtain ⟨p,hp,e⟩ := h
  exact ⟨p,hp,by rw [← commute, e]⟩

/-- The converse, including the fixed single letter for the zero row. -/
theorem shape {w : Word} (h : Periodic (machine k).psi w) :
    ∃ u, w = word u := by
  by_cases e : w = [A]
  · exact ⟨[],e⟩
  have hc := periodic_chop k h e
  obtain ⟨z,b,hw⟩ := ending k h e
  have form : w = (z ++ [A]) ++ [sym b,A] := by simpa using hw
  have short : (chop w).length < w.length := by
    rw [form, chop_append]; simp
  obtain ⟨u,hu⟩ := shape hc
  refine ⟨u ++ [b], ?_⟩
  rw [word_snoc, ← hu, form, chop_append]
termination_by w.length

end Pairs
end ScannerDuality
