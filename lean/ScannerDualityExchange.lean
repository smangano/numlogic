import ScannerDualityPairs

/-!
# Periodic words for 315 and 321

Both tables exchange B and C between consecutive copies of A.
315 can do this in both directions only for alternating choices.
-/

namespace ScannerDuality
namespace Pairs

def flip (u : List Bool) : List Bool := u.map Bool.not

theorem flip_flip (u : List Bool) : flip (flip u) = u := by
  induction u <;> simp_all [flip]

theorem word_cons (d : Bool) (u : List Bool) :
    word (d::u) = A :: sym d :: word u := rfl

def carry (k d : Bool) : Fin 2 := if k && !d then 0 else 1

/-- A B needs an incoming one. Both inputs work at C. -/
def Allowed (k : Bool) (b : Fin 2) : List Bool → Prop
  | [] => True
  | d::u => (b = 1 ∨ d = true) ∧ Allowed k (carry k d) u

def Legal (k : Bool) (u : List Bool) := Allowed k 1 u ∧ Allowed k 1 (flip u)

def Alternating : List Bool → Prop
  | [] | [_] => True
  | i::j::u => i ≠ j ∧ Alternating (j::u)

variable (k : Bool)

theorem good_feed (d : Bool) (b : Fin 2) (hb : b = 1 ∨ d = true) (u : List Bool) :
    (machine k).feed (tail (d::u)) b =
      A :: sym (!d) :: (machine k).feed (tail u) (carry k d) := by
  have casesb : b = 0 ∨ b = 1 := by omega
  rcases casesb with rfl | rfl <;> cases k <;> cases d <;> first | rfl | simp at hb

theorem bad_feed (u : List Bool) :
    (machine k).feed (tail (false::u)) 0 = B :: B :: (machine k).feed (tail u) 1 := by
  cases k <;> rfl

theorem psi_word (u : List Bool) :
    (machine k).psi (word u) = (machine k).feed (tail u) 1 := by
  have left : (machine k).feed (word u) 0 = B :: (machine k).feed (tail u) 1 := by
    cases k <;> rfl
  have silent : (machine k).scan B 0 = 0 := by cases k <;> decide +kernel
  rw [Scanner.psi, left]
  cases u with
  | nil =>
    have empty : (machine k).feed (tail []) 1 = [A] := by cases k <;> rfl
    rw [empty]
    simp [Scanner.strip, silent, noisy k]
  | cons d u =>
    rw [good_feed k d 1 (Or.inl rfl)]
    simp [Scanner.strip, silent, noisy k]

theorem legal_pair (i j : Bool) (u : List Bool) :
    Legal k (i::j::u) ↔ (k = false ∨ i ≠ j) ∧ Legal k (j::u) := by
  cases k <;> cases i <;> cases j <;> simp [Legal, Allowed, flip, carry]

theorem legal_iff (u : List Bool) : Legal k u ↔ k = false ∨ Alternating u := by
  induction u with
  | nil => simp [Legal, Allowed, flip, Alternating]
  | cons i u ih =>
    cases u with
    | nil => simp [Legal, Allowed, flip, Alternating]
    | cons j u => rw [legal_pair, ih, Alternating]; grind

theorem feed_words (b : Fin 2) (u v : List Bool) :
    (machine k).feed (tail u) b = word v ↔ Allowed k b u ∧ v = flip u := by
  induction u generalizing b v with
  | nil =>
    have empty : (machine k).feed (tail []) b = [A] := by cases k <;> rfl
    rw [empty]
    cases v <;> simp [Allowed, flip, word, tail]
  | cons d u ih =>
    by_cases hb : b = 1 ∨ d = true
    · rw [good_feed k d b hb, Allowed, and_iff_right hb]
      cases v with
      | nil => simp [word, tail, flip]
      | cons i v =>
        have same : ∀ i j, sym i = sym j ↔ j = i := by decide
        have e : flip (d::u) = (!d)::flip u := rfl
        rw [word_cons, e]
        simp only [List.cons.injEq, true_and, same, ih]
        grind
    · have hd : d = false := by cases d <;> simp_all
      have h0 : b = 0 := by omega
      subst d b
      rw [bad_feed]
      simp [Allowed, word, A, B]

theorem psi_word_iff (u v : List Bool) :
    (machine k).psi (word u) = word v ↔ Allowed k 1 u ∧ v = flip u := by
  rw [psi_word, feed_words]

theorem flip_step {u : List Bool} (h : Legal k u) :
    (machine k).psi (word u) = word (flip u) := (psi_word_iff k _ _).mpr ⟨h.1,rfl⟩

theorem twice {u : List Bool} (h : Legal k u) :
    steps (machine k).psi (word u) 2 = word u := by
  change (machine k).psi ((machine k).psi (word u)) = word u
  rw [flip_step k h]
  exact (psi_word_iff k _ _).mpr ⟨h.2,(flip_flip u).symm⟩

theorem periodic_word_iff (u : List Bool) :
    Periodic (machine k).psi (word u) ↔ Legal k u := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := shape k h.next
    obtain ⟨s,hs⟩ := shape k h.next.next
    rw [hv] at hs
    obtain ⟨hu,rfl⟩ := (psi_word_iff k u v).mp hv
    exact ⟨hu, ((psi_word_iff k _ _).mp hs).1⟩
  · exact fun h => ⟨2,by decide,twice k h⟩

theorem classification (w : Word) :
    Periodic (machine k).psi w ↔ ∃ u, w = word u ∧ (k = false ∨ Alternating u) := by
  constructor
  · intro h
    obtain ⟨u,rfl⟩ := shape k h
    exact ⟨u,rfl,(legal_iff k _).mp ((periodic_word_iff k _).mp h)⟩
  · rintro ⟨u,rfl,h⟩
    exact (periodic_word_iff k _).mpr ((legal_iff k _).mpr h)

theorem least_two {b : Bool} {u : List Bool} (h : Legal k (b::u)) :
    Least (machine k).psi (word (b::u)) 2 := by
  refine ⟨by decide,twice k h,fun d hd ret => ?_⟩
  by_cases he : d = 1
  · subst d
    have e := word_injective ((flip_step k h).symm.trans ret)
    cases b <;> simp [flip] at e
  · omega

theorem row_two {b : Bool} {u : List Bool} (h : Legal k (b::u)) :
    Least (machine k).tick ((machine k).row (word (b::u))) 2 :=
  ((machine k).least_iff ((periodic_word_iff k _).mpr h) 2).mpr (least_two k h)

theorem positive_iff (x : Nat) :
    Periodic (machine k).tick x ∧ 0 < x ↔
      ∃ b u, x = (machine k).row (word (b::u)) ∧ (k = false ∨ Alternating (b::u)) := by
  constructor
  · rintro ⟨h,pos⟩
    obtain ⟨w,⟨hw,rfl⟩,_⟩ := (machine k).cycles h
    obtain ⟨u,rfl,ha⟩ := (classification k _).mp hw
    cases u with
    | nil => exact False.elim (Nat.ne_of_gt pos (row_A k))
    | cons b u => exact ⟨b,u,rfl,ha⟩
  · rintro ⟨b,u,rfl,ha⟩
    have h := (legal_iff k _).mpr ha
    have e := row_two k h
    refine ⟨⟨2,e.1,e.2.1⟩,Nat.pos_of_ne_zero ?_⟩
    rw [Ne, row_zero_iff k ((periodic_word_iff k _).mpr h), word_cons]
    simp

open Scanner

/-- After two steps, two letters are fresh. The older ones retain
the original stack shifted right by two bits. -/
theorem row_chop {w : Word} (h : Periodic (machine k).psi w) (ne : w ≠ [A]) :
    (machine k).row (chop w) = (machine k).row w / 4 := by
  have ret : steps (machine k).psi w 2 = w := by
    obtain ⟨u,rfl⟩ := shape k h
    exact twice k ((periodic_word_iff k u).mp h)
  obtain ⟨v,hv,sv⟩ := (machine k).read_suffix w 0 2
  have len : 2 < w.length := by
    obtain ⟨u,b,e⟩ := ending k h ne
    rw [e]; simp
  have last : ∃ a b, (machine k).read [] ((machine k).stack w 0) 2 = [a,b] := by
    simp [Scanner.read, feed]
  obtain ⟨a,b,e⟩ := last
  rw [(machine k).read_pos w 1, hv, e] at ret
  have shorten : chop w = (machine k).strip v := by
    rw [← ret]
    unfold strip
    rw [List.dropWhile_append]
    split
    · rename_i cond
      have suf : (machine k).strip [a,b] <:+ [a,b] := List.dropWhile_suffix _
      have bound := suf.length_le
      rw [← ret,strip,List.dropWhile_append,if_pos cond] at len
      change 2 < ((machine k).strip [a,b]).length at len
      exact False.elim (Nat.not_lt.mpr bound len)
    · exact chop_append _ a b
  rw [shorten, row, stack_strip, row]
  simp only [Nat.zero_div, show 2^2 = 4 by decide] at sv
  rw [sv]
  omega

/-- The number of choices in a positive periodic column is exactly
the base-four length of its decoded integer. -/
theorem digits {w : Word} (h : Periodic (machine k).psi w) (m : Nat)
    (len : w.length = 2*(m+1)+1) :
    4^m ≤ (machine k).row w ∧ (machine k).row w < 4^(m+1) := by
  induction m generalizing w with
  | zero =>
    have ne : w ≠ [A] := by intro e; simp [e] at len
    have pos := mt (row_zero_iff k h).mp ne
    obtain ⟨v,b,e⟩ := ending k h ne
    have nil : v = [] := by rw [e] at len; simpa using len
    have sing : chop w = [A] := by rw [e,nil]; exact chop_append [A] _ _
    have q := row_chop k h ne
    rw [sing,row_A] at q
    omega
  | succ m ih =>
    have ne : w ≠ [A] := by intro e; simp [e] at len
    have short : (chop w).length = 2*(m+1)+1 := by
      simp only [chop, List.length_reverse, List.length_drop, len]
      omega
    have bounds := ih (periodic_chop k h ne) short
    rw [row_chop k h ne] at bounds
    rw [Nat.pow_succ 4 (m+1), Nat.pow_succ 4 m]
    omega

/-- The scanner dual with B first picks exactly one member per
complementary pair. The other m choices are unrestricted on 321. -/
def choices (k : Bool) (b : Bool) : Nat → List (List Bool)
  | 0 => [[b]]
  | m+1 =>
    if k then (choices k (!b) m).map (b :: ·)
    else (choices k false m ++ choices k true m).map (b :: ·)

theorem mem_choices (b : Bool) (m : Nat) (u : List Bool) :
    u ∈ choices k b m ↔ u.head? = some b ∧ u.length = m+1 ∧ Legal k u := by
  induction m generalizing b u with
  | zero =>
    cases u with
    | nil => simp [choices]
    | cons i u =>
      cases u <;> simp [choices, Legal, Allowed, flip]
  | succ m ih =>
    cases u with
    | nil => simp [choices]; split <;> simp
    | cons i u =>
      cases u with
      | nil =>
        cases k <;> simp [choices] <;> simp [ih]
      | cons j v =>
        cases k <;> cases b <;> cases i <;> cases j <;>
          simp [choices, ih, legal_pair]

theorem choices_count (b : Bool) (m : Nat) :
    (choices k b m).Nodup ∧ (choices k b m).length = if k then 1 else 2^m := by
  induction m generalizing b with
  | zero => simp [choices]
  | succ m ih =>
    have disjoint : ∀ a ∈ choices k false m, ∀ c ∈ choices k true m, a ≠ c := by
      rintro a ha _ hc rfl
      have h₁ := ((mem_choices k _ _ _).mp ha).1
      have h₂ := ((mem_choices k _ _ _).mp hc).1
      simp [h₁] at h₂
    cases k with
    | true =>
      rw [choices,if_pos rfl]
      exact ⟨List.Pairwise.map _ (by simp) (ih (!b)).1,by simp [(ih (!b)).2]⟩
    | false =>
      have nd := List.nodup_append.mpr ⟨(ih false).1,(ih true).1,disjoint⟩
      rw [choices,if_neg (by decide)]
      exact ⟨List.Pairwise.map _ (by simp) nd,by
        simp [(ih false).2,(ih true).2,Nat.pow_succ]; omega⟩

/-- The two lists, one for each initial choice, represent the two
phases of all the cycles of m+1 base-four digits. -/
def rows (k b : Bool) (m : Nat) : List Nat :=
  (choices k b m).map (fun u => (machine k).row (word u))

theorem rows_count (b : Bool) (m : Nat) :
    (rows k b m).Nodup ∧ (rows k b m).length = if k then 1 else 2^m := by
  obtain ⟨nd,len⟩ := choices_count k b m
  refine ⟨?_,by rw [rows,List.length_map,len]⟩
  rw [rows,List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ nd
  intro u v hu hv diff e
  have per (a : List Bool) (ha : a ∈ choices k b m) :=
    (periodic_word_iff k a).mpr ((mem_choices k _ _ _).mp ha).2.2
  exact diff (word_injective ((machine k).periodic_injective (per u hu) (per v hv) e))

theorem row_mem {u : List Bool} (h : Legal k u) (b : Bool) (m : Nat) :
    (machine k).row (word u) ∈ rows k b m ↔ u.head? = some b ∧ u.length = m+1 := by
  constructor
  · intro mem
    obtain ⟨v,hv,e⟩ := List.mem_map.mp mem
    have g := (mem_choices k _ _ _).mp hv
    have same := (machine k).periodic_injective
      ((periodic_word_iff k _).mpr g.2.2) ((periodic_word_iff k _).mpr h) e
    rw [← word_injective same]
    exact ⟨g.1,g.2.1⟩
  · intro hu
    exact List.mem_map.mpr ⟨u,(mem_choices k _ _ _).mpr ⟨hu.1,hu.2,h⟩,rfl⟩

theorem switch {b : Bool} {m x : Nat} (mem : x ∈ rows k b m) :
    x ∉ rows k (!b) m ∧ (machine k).tick x ∈ rows k (!b) m ∧ Least (machine k).tick x 2 := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
  obtain ⟨hd,len,h⟩ := (mem_choices k _ _ _).mp hu
  have g : Legal k (flip u) := ⟨h.2,by rw [flip_flip]; exact h.1⟩
  rw [← (machine k).row_psi, flip_step k h, row_mem k h, row_mem k g]
  cases u with
  | nil => simp at hd
  | cons i u =>
    refine ⟨?_,?_,row_two k h⟩
    · simp [hd]
    · cases b <;> cases i <;> simp_all [flip]

theorem coverage (m x : Nat) :
    (Periodic (machine k).tick x ∧ 4^m ≤ x ∧ x < 4^(m+1)) ↔
      ∃ b, x ∈ rows k b m := by
  constructor
  · rintro ⟨hx,lo,hi⟩
    have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 4)) lo
    obtain ⟨b,u,rfl,alt⟩ := (positive_iff k x).mp ⟨hx,pos⟩
    have h := (legal_iff k _).mpr alt
    obtain ⟨l,r⟩ := digits k ((periodic_word_iff k _).mpr h) u.length (word_length _)
    have eq : u.length = m := by
      have f : ∀ a b : Nat, 4^a < 4^(b+1) → a ≤ b := by
        intro a b e
        exact Nat.le_of_not_gt fun g => Nat.not_lt.mpr (Nat.pow_le_pow_right (by decide) g) e
      exact Nat.le_antisymm (f _ _ (Nat.lt_of_le_of_lt l hi)) (f _ _ (Nat.lt_of_le_of_lt lo r))
    exact ⟨b,(row_mem k h b m).mpr ⟨rfl, by simp [eq]⟩⟩
  · rintro ⟨b,mem⟩
    have ret := (switch k mem).2.2
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,len,h⟩ := (mem_choices k _ _ _).mp hu
    exact ⟨⟨2,ret.1,ret.2.1⟩,digits k ((periodic_word_iff k _).mpr h) m (by rw [word_length,len])⟩

/-- The two-digit examples in the accompanying note. -/
theorem examples :
    (machine true).psi [A,B,A,B,A] = [A,C,B,B,A] ∧
    (machine false).psi [A,B,A,B,A] = [A,C,A,C,A] ∧
    rows true false 1 = [9] ∧ rows true true 1 = [14] ∧
    rows false false 1 = [10,11] ∧ rows false true 1 = [14,15] := by
  decide +kernel

end Pairs
end ScannerDuality
