import SmallMachine315Words

/-!
# What finite memory preserves across a cut

At a bit the marker sees the state reached by reading all lower bits,
and the entire unread integer starting with the current bit. Only the
state update is restricted to the current state and the single bit.
A common high word reached in the same state thus has identical marks,
even if it begins at different offsets in the two input words.
-/

namespace SmallMachine315
open SmallMachineSlow SmallMachinePump

variable {Q : Type} (δ : Q → Bit → Q)

/-- Read the given bits in order, starting with the least significant. -/
def feed (q : Q) (bs : Word) : Q := bs.foldl δ q

/-- One mark per actual bit, keeping the original place values. -/
def mask (mark : Q → Nat → Bool) (q : Q) (x : Nat) : Nat :=
  if x = 0 then 0
  else (mark q x).toNat + 2 * mask mark (δ q (low x)) (x / 2)
termination_by x
decreasing_by omega

private theorem put_pos (bs : Word) (z : Nat) (hz : 0 < z) :
    0 < put bs z := by
  induction bs with
  | nil => exact hz
  | cons b bs ih => rw [put]; omega

/-- Removing the low marks leaves the mask computed in the state at the cut.
Positivity ensures all the low bits are actually present. -/
theorem mask_cut (mark : Q → Nat → Bool) (q : Q) (bs : Word) (z : Nat) (hz : 0 < z) :
    mask δ mark q (put bs z) / 2^bs.length = mask δ mark (feed δ q bs) z := by
  induction bs generalizing q with
  | nil => simp [put, feed]
  | cons b bs ih =>
    have div : put (b :: bs) z / 2 = put bs z := by rw [put]; omega
    have head : mask δ mark q (put (b :: bs) z) / 2 =
        mask δ mark (δ q b) (put bs z) := by
      rw [mask, if_neg (Nat.ne_of_gt (put_pos _ _ hz)), low_put, div]
      cases mark q (put (b :: bs) z) <;> simp <;> omega
    rw [List.length_cons, Nat.pow_succ', ← Nat.div_div_eq_div_mul, head, ih]
    rfl

/-- An infinite sequence covered by a finite list must repeat. -/
private theorem repetition (states : List Q) (f : Nat → Q) (cover : ∀ n, f n ∈ states) :
    ∃ r a : Nat, 0 < a ∧ f (r+a) = f r := by
  induction states generalizing f with
  | nil => simpa using cover 0
  | cons x xs ih =>
    by_cases seen : ∃ n, f n = x
    · obtain ⟨n,hn⟩ := seen
      by_cases again : ∃ a, 0 < a ∧ f (n+a) = x
      · obtain ⟨a,ha,eq⟩ := again
        exact ⟨n,a,ha,eq.trans hn.symm⟩
      have tail (i : Nat) : f (n+(1+i)) ∈ xs := by
        apply (List.mem_cons.mp (cover _)).resolve_left
        exact fun eq => again ⟨1+i,by omega,eq⟩
      obtain ⟨r,a,ha,eq⟩ := ih (fun i => f (n+(1+i))) tail
      exact ⟨n+(1+r),a,ha,by simpa [Nat.add_assoc] using eq⟩
    · exact ih f fun n => (List.mem_cons.mp (cover n)).resolve_left fun eq => seen ⟨n,eq⟩

private theorem feed_append (q : Q) (u v : Word) :
    feed δ q (u ++ v) = feed δ (feed δ q u) v := by
  simp [feed]

private theorem feed_add (q : Q) (w : Word) (m n : Nat) :
    feed δ q (repeatWord w (m+n)) = feed δ (feed δ q (repeatWord w m)) (repeatWord w n) := by
  induction m generalizing q with
  | zero => simp [repeatWord, feed]
  | succ m ih => rw [Nat.succ_add, repeatWord, feed_append, ih, repeatWord, feed_append δ q]

private theorem feed_mul (q : Q) (w : Word) (r a : Nat)
    (loop : feed δ q (repeatWord w (r+a)) = feed δ q (repeatWord w r)) (n : Nat) :
    feed δ q (repeatWord w (r+a*n)) = feed δ q (repeatWord w r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, feed_add, ih, ← feed_add, loop]

/-- Shift a positive number of copies from one block to another without
changing the state at the upper cut. The product is a common multiple
of the two return times. -/
theorem sync (q : Q) (u v w : Word) (finite : ∃ l : List Q, ∀ q, q ∈ l) :
    ∃ r s j : Nat, 0 < j ∧
      feed δ q (repeatWord u r ++ v ++ repeatWord w (s+j)) =
      feed δ q (repeatWord u (r+j) ++ v ++ repeatWord w s) := by
  obtain ⟨states,all⟩ := finite
  obtain ⟨r,a,ha,hu⟩ := repetition states (fun i => feed δ q (repeatWord u i)) (fun _ => all _)
  let p := feed δ (feed δ q (repeatWord u r)) v
  obtain ⟨s,b,hb,hw⟩ := repetition states (fun i => feed δ p (repeatWord w i)) (fun _ => all _)
  refine ⟨r,s,a*b,Nat.mul_pos ha hb,?_⟩
  simp only [feed_append]
  rw [feed_mul δ q u r a hu b, Nat.mul_comm a b]
  exact feed_mul δ p w s b hw a

end SmallMachine315
