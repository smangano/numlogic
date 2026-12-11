import CollatzHankelBox

/-!
# The cost of changing a recurrence at the next term

The argument works for any sequence of natural numbers, using rational
recurrences with integer numerators and a common denominator. The two
coefficient lists act on opposite sides of the same rectangular array.
When their orders fit inside the old prefix, the two evaluations must
agree at the new term. The exact update is the classical Berlekamp–Massey
rule, here proved directly over rational coefficients.
-/

namespace CollatzOrderJump

open CollatzHankelBox

/-- The original coefficients still work, even if the new recurrence
uses a different order and denominator. -/
theorem extend (b : Nat → Nat) (n r s : Nat) (q : Int) (c : List Int)
    (len : c.length = r)
    (old : ∀ i, i+r < n → q * (b (i+r) : Int) = dot c (fun j => b (i+j)))
    (new : Recurs b s (n+1)) (room : r+s ≤ n) :
    ∀ i, i+r < n+1 → q * (b (i+r) : Int) = dot c (fun j => b (i+j)) := by
  obtain ⟨p, d, hp, ld, next⟩ := new
  intro i hi
  by_cases before : i+r < n
  · exact old i before
  let M := fun j k => b (i-s+j+k)
  have rows (j : Nat) (hj : j < c.length) :
      dot d (M j) = p * (b (i+j) : Int) := by
    have e := next (i-s+j) (by omega)
    rw [show i-s+j+s = i+j by omega] at e
    exact e.symm
  have cols (k : Nat) (hk : k < d.length) :
      dot c (fun j => M j k) = q * (b (i-s+r+k) : Int) := by
    have e := old (i-s+k) (by omega)
    rw [Nat.add_right_comm (i-s) k r] at e
    rw [e]
    exact congrArg (dot c) (funext (fun j => congrArg b (Nat.add_right_comm (i-s) j k)))
  have corner := next (i-s+r) (by omega)
  rw [show i-s+r+s = i+r by omega] at corner
  have eq := commute c d M
  rw [lin_scale c p (fun j => b (i+j)) _ rows, lin_scale d q (fun k => b (i-s+r+k)) _ cols,
    ← corner, Int.mul_left_comm q p] at eq
  exact Int.eq_of_mul_eq_mul_left hp eq.symm

/-- A failed order r at the first new term forces every replacement
order s to satisfy r+s > n, where the original prefix has length n. -/
theorem jump (b : Nat → Nat) (n r s : Nat) (old : Recurs b r n)
    (fails : ¬ Recurs b r (n+1)) (new : Recurs b s (n+1)) : n < r+s := by
  apply Nat.lt_of_not_ge
  intro room
  obtain ⟨q, c, hq, len, eq⟩ := old
  exact fails ⟨q, c, hq, len, extend b n r s q c len eq new room⟩

/-- If every sufficiently long prefix admits order at most half its
length, one fixed coefficient list predicts the entire infinite sequence. -/
theorem freeze_coefficients (b : Nat → Nat) (N : Nat)
    (half : ∀ n ≥ N, ∃ r, 2*r ≤ n ∧ Recurs b r n) :
    ∃ (r : Nat) (q : Int) (c : List Int), 2*r ≤ N ∧ q ≠ 0 ∧ c.length = r ∧
      ∀ i, q * (b (i+r) : Int) = dot c (fun j => b (i+j)) := by
  obtain ⟨r, hr, q, c, hq, len, init⟩ := half N (Nat.le_refl _)
  refine ⟨r, q, c, hr, hq, len, ?_⟩
  have predict (t : Nat) : ∀ i, i+r < N+t →
      q * (b (i+r) : Int) = dot c (fun j => b (i+j)) := by
    induction t with
    | zero => exact init
    | succ t ih =>
      obtain ⟨s, hs, new⟩ := half (N+t+1) (by omega)
      exact extend b (N+t) r s q c len ih new (by omega)
  intro i
  exact predict (i+r+1) i (by omega)

theorem freeze (b : Nat → Nat) (N : Nat)
    (half : ∀ n ≥ N, ∃ r, 2*r ≤ n ∧ Recurs b r n) :
    ∃ r, 2*r ≤ N ∧ ∀ n, Recurs b r n := by
  obtain ⟨r,q,c,hr,hq,len,predict⟩ := freeze_coefficients b N half
  exact ⟨r, hr, fun _ => ⟨q, c, hq, len, fun i _ => predict i⟩⟩

/-! ## Exact order after a failed prediction

At the last strict increase in order, the previous failed relation
provides a nonzero discrepancy. Shift it to the current failure, then
subtract a suitable multiple to cancel that failure without altering any
earlier prediction. This is the order update of Berlekamp and Massey.
-/

private def window (b : Nat → Nat) (c : List Int) (i : Nat) :=
  dot c (fun j => b (i+j))

private theorem head (b : Nat → Nat) (a : Int) (c : List Int) (i : Nat) :
    window b (a :: c) i = a * (b i : Int) + window b c (i+1) := by
  simp only [window, dot, Nat.add_zero, Nat.add_succ, Nat.succ_add]

private theorem append (b : Nat → Nat) (c d : List Int) (i : Nat) :
    window b (c ++ d) i = window b c i + window b d (i + c.length) := by
  induction c generalizing i with
  | nil => simp [window, dot]
  | cons a c ih =>
    rw [List.cons_append, head, ih, head, List.length_cons, Nat.add_right_comm i 1,
      Nat.add_assoc]
    rw [Int.add_assoc]

private theorem zeros (b : Nat → Nat) (n i : Nat) :
    window b (List.replicate n 0) i = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, head, ih, Int.zero_mul, Int.add_zero]

private theorem pad (b : Nat → Nat) (c : List Int) (l r : Nat) :
    ∃ d : List Int, d.length = l + c.length + r ∧
      ∀ i, window b d i = window b c (i+l) := by
  refine ⟨List.replicate l 0 ++ c ++ List.replicate r 0, by simp [Nat.add_assoc], fun i => ?_⟩
  rw [append, zeros, Int.add_zero, append, zeros, Int.zero_add, List.length_replicate]

private theorem combine (b : Nat → Nat) (c d : List Int) (u v : Int)
    (len : c.length = d.length) :
    ∃ p : List Int, p.length = c.length ∧
      ∀ i, window b p i = u * window b c i - v * window b d i := by
  induction c generalizing d with
  | nil =>
    have hd : d = [] := List.eq_nil_of_length_eq_zero len.symm
    exact ⟨[], rfl, by simp [hd, window, dot]⟩
  | cons a c ih =>
    cases d with
    | nil => simp at len
    | cons z d =>
      obtain ⟨p, hp, val⟩ := ih d (by simpa using len)
      refine ⟨(u*a-v*z) :: p, by simp [hp], fun i => ?_⟩
      rw [head, val, head, head, Int.sub_mul, Int.mul_assoc, Int.mul_assoc v,
        Int.mul_add, Int.mul_add v]
      omega

private theorem correct (b : Nat → Nat) (n r k s : Nat) (past : k < n)
    (split : k+1 = r+s) (pos : 0 < r) (current : Recurs b r n)
    (prior : Recurs b s k) (failure : ¬ Recurs b s (k+1)) :
    Recurs b (max r (n+1-r)) (n+1) := by
  obtain ⟨q, c, hq, lc, now⟩ := current
  obtain ⟨p, d, hp, ld, thenEq⟩ := prior
  let t := max r (n+1-r)
  let l := t-r
  let h := t-(n+1-r)
  have tr : r ≤ t := Nat.le_max_left _ _
  have ts : n+1-r ≤ t := Nat.le_max_right _ _
  have tl : l+r = t := by unfold l; omega
  have th : h+s+(n-k) = t := by unfold h; omega
  let a := q * (b n : Int) - window b c (n-r)
  let e := p * (b k : Int) - window b d (k-s)
  have ne : e ≠ 0 := by
    intro zero
    apply failure
    refine ⟨p, d, hp, ld, fun i hi => ?_⟩
    by_cases before : i+s < k
    · exact thenEq _ before
    rw [show i+s = k by omega, show i = k-s by omega]
    unfold e window at zero
    omega
  -- The new list has a padded current predictor and a shifted discrepancy.
  obtain ⟨c', lenC, valC⟩ := pad b c l 0
  obtain ⟨d', lenD, valD⟩ := pad b (d ++ [-p]) h (n-k-1)
  simp only [List.length_append, List.length_cons, List.length_nil, ld] at lenD
  obtain ⟨w, lenW, valW⟩ := combine b c' d' e a (by omega)
  change Recurs b t (n+1)
  refine ⟨e*q, w, Int.mul_ne_zero ne hq, by omega, fun i hi => ?_⟩
  change e*q * (b (i+t) : Int) = window b w i
  have balance :
      e * (q * (b (i+t) : Int) - window b c (i+l)) =
        a * (p * (b (i+h+s) : Int) - window b d (i+h)) := by
    by_cases early : i+t < n
    · have left := now (i+l) (by omega)
      have right := thenEq (i+h) (by omega)
      rw [show i+l+r = i+t by omega] at left
      unfold window
      rw [left, right, Int.sub_self, Int.sub_self, Int.mul_zero, Int.mul_zero]
    · rw [show i+t = n by omega, show i+l = n-r by omega,
        show i+h+s = k by omega, show i+h = k-s by omega]
      exact Int.mul_comm e a
  rw [valW, valC, valD, append, ld, head, show window b [] (i+h+s+1) = 0 by rfl,
    Int.add_zero, Int.neg_mul, Int.mul_assoc, Int.mul_add a, Int.mul_neg]
  rw [Int.mul_sub, Int.mul_sub] at balance
  omega

/-- Minimal rational recurrence order on a prefix of length n. -/
def Least (b : Nat → Nat) (r n : Nat) : Prop :=
  Recurs b r n ∧ ∀ s, Recurs b s n → r ≤ s

theorem restrict (b : Nat → Nat) (r n m : Nat) (h : Recurs b r n) (le : m ≤ n) :
    Recurs b r m := by
  obtain ⟨q, c, ne, len, eq⟩ := h
  exact ⟨q, c, ne, len, fun i hi => eq i (by omega)⟩

private theorem trivial_order (b : Nat → Nat) (n : Nat) : Recurs b n n :=
  ⟨1, List.replicate n 0, by decide, List.length_replicate, fun _ h => by omega⟩

private def Witness (b : Nat → Nat) (r n : Nat) : Prop :=
  r = 0 ∨ ∃ k s, k < n ∧ k+1 = r+s ∧ Recurs b s k ∧ ¬ Recurs b s (k+1)

private theorem upper (b : Nat → Nat) (r n : Nat) (old : Recurs b r n)
    (w : Witness b r n) : Recurs b (max r (n+1-r)) (n+1) := by
  by_cases zero : r = 0
  · rw [zero, Nat.sub_zero, Nat.max_eq_right (Nat.zero_le _)]
    exact trivial_order b _
  obtain ⟨k,s,past,split,prior,failure⟩ := w.resolve_left zero
  exact correct b n r k s past split (by omega) old prior failure

/-- Maintain a witness to the last strict increase in order. -/
private theorem certificate (b : Nat → Nat) (n : Nat) :
    ∃ r, Least b r n ∧ Witness b r n := by
  induction n with
  | zero => exact ⟨0, ⟨trivial_order b 0, fun _ _ => Nat.zero_le _⟩, Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨r, ⟨old, least⟩, w⟩ := ih
    have lower (s : Nat) (new : Recurs b s (n+1)) : r ≤ s :=
      least s (restrict b s _ _ new (by omega))
    by_cases ok : Recurs b r (n+1)
    · refine ⟨r, ⟨ok, lower⟩, ?_⟩
      rcases w with h | ⟨k,s,hk,rest⟩
      · exact Or.inl h
      · exact Or.inr ⟨k,s,by omega,rest⟩
    · have up := upper b r n old w
      have bigger : r < max r (n+1-r) := by
        have ne : max r (n+1-r) ≠ r := fun h => ok (h ▸ up)
        omega
      refine ⟨_, ⟨up, fun s new => ?_⟩, Or.inr ⟨n,r,by omega,by omega,old,ok⟩⟩
      have := lower s new
      have := jump b n r s old ok new
      omega

theorem least_exists (b : Nat → Nat) (n : Nat) : ∃ r, Least b r n := by
  obtain ⟨r, least, _⟩ := certificate b n
  exact ⟨r, least⟩

/-- A prefix of minimum order r can always absorb one further term
with order at most max(r,n+1−r). -/
theorem upper_jump (b : Nat → Nat) (n r : Nat) (old : Least b r n) :
    Recurs b (max r (n+1-r)) (n+1) := by
  obtain ⟨t, prev, w⟩ := certificate b n
  have eq := Nat.le_antisymm (old.2 t prev.1) (prev.2 r old.1)
  rw [eq]
  exact upper b t n prev.1 w

/-- At a strict jump, the two consecutive minimum orders sum to the
new prefix length. -/
theorem exact_jump (b : Nat → Nat) (n r s : Nat) (old : Least b r n)
    (new : Least b s (n+1)) (rise : r < s) : r+s = n+1 := by
  have low := jump b n r s old.1 (fun h => Nat.not_le_of_lt rise (new.2 _ h)) new.1
  have high := new.2 _ (upper_jump b n r old)
  omega

/-- A zero on the oldest input raises the order by one. -/
theorem raise_order (b : Nat → Nat) (r n : Nat) (h : Recurs b r n) :
    Recurs b (r+1) n := by
  obtain ⟨q,c,ne,len,step⟩ := h
  refine ⟨q, 0 :: c, ne, by simp [len], fun i hi => ?_⟩
  change q * (b (i+(r+1)) : Int) = window b (0 :: c) i
  rw [head, Int.zero_mul, Int.zero_add, show i+(r+1) = i+1+r by omega]
  exact step _ (by omega)

/-- An almost full-order prefix was preceded by a jump from a small
order. The old prefix may be shorter, but its length is at least half
the chosen scale rounded down when the new order exceeds half. -/
theorem cheap_of_extreme (b : Nat → Nat)
    (high : ∀ D N : Nat, ∃ m > N, ∀ s, Recurs b s m → D*m < D*s + m) :
    ∀ D start : Nat, ∃ n ≥ start, ∃ r, D*r ≤ n ∧ Recurs b r n := by
  intro D start
  obtain ⟨m, hm, big⟩ := high (D+2) (2*start+2)
  obtain ⟨r, least, w⟩ := certificate b m
  have le := least.2 _ (trivial_order b m)
  have large := big r least.1
  rw [Nat.add_mul, Nat.add_mul] at large
  have cmp := Nat.mul_le_mul_left D le
  have half : m < 2*r := by omega
  obtain ⟨k,s,past,split,prior,_⟩ := w.resolve_left (by omega)
  have prod := Nat.mul_le_mul_left D (show r+s ≤ m by omega)
  rw [Nat.mul_add] at prod
  exact ⟨k, by omega, s, by omega, prior⟩

end CollatzOrderJump
