import CollatzOrderDichotomy
import CollatzLinearContinuation
import CollatzIntegerRigidity

/-!
# A square-root gap at both ends of the order range

Here r is the order of a homogeneous rational recurrence on the first n
weighted corrections of the ordinary shortcut. After allowing for seed
width, one prefix with (r+1)² ≤ n forces the same order to work forever.
The jump formula then gives a universal upper bound, even for an orbit
whose ultimate fate is unknown.
-/

namespace CollatzOrderBounds

open CollatzHankelBox CollatzHankelGrowth CollatzOrderJump CollatzOrderDichotomy
open CollatzLinearContinuation CollatzIntegerRigidity

private theorem zero_continuation (x n : Nat)
    (h : Recurs (forcing false x) 0 n) :
    ∃ z b : Nat → Nat, z 0 = 1 ∧
      (∀ i, z (i+1) = if b i = 0 then 6*z i else 2*z i) ∧
      (∀ i, b i = 0 ∨ b i = z i) ∧ (∀ m, Recurs b 0 m) ∧
      ∀ i < n, b i = forcing false x i := by
  obtain ⟨q,c,ne,len,rule⟩ := h
  have empty := List.eq_nil_of_length_eq_zero len
  subst c
  refine ⟨fun i => 6^i, fun _ => 0, rfl, fun i => Nat.pow_succ',
    fun _ => .inl rfl, fun _ => ⟨1,[],by decide,rfl,fun _ _ => rfl⟩,?_⟩
  intro i hi
  have h := rule i hi
  rw [dot, Nat.add_zero] at h
  exact (Int.natCast_eq_zero.mp ((Int.mul_eq_zero.mp h).resolve_left ne)).symm

/-- The finite test has two independent costs. The quadratic length
propagates the Boolean identity, and the linear length plus input width
identifies its unique continuation with the positive integer's orbit. -/
theorem all_lengths (x w n r : Nat) (width : x < 2^w)
    (square : (r+1)*(r+1) ≤ n) (bits : 16*r+3+w ≤ n)
    (h : Recurs (forcing false x) r n) :
    ∀ m, Recurs (forcing false x) r m := by
  have cont : ∃ z b : Nat → Nat, z 0 = 1 ∧
      (∀ i, z (i+1) = if b i = 0 then 6*z i else 2*z i) ∧
      (∀ i, b i = 0 ∨ b i = z i) ∧ (∀ m, Recurs b r m) ∧
      ∀ i < n, b i = forcing false x i := by
    by_cases zero : r = 0
    · subst r
      exact zero_continuation x n h
    · exact continuation x r n (by omega) square h
  obtain ⟨z,b,z0,zs,bs,ann,same⟩ := cont
  rwa [← rigid x w n r z b width bits z0 zs bs ann same]

/-- Even the original coefficients predict the entire future. -/
theorem forever (x w n r : Nat) (width : x < 2^w)
    (square : (r+1)*(r+1) ≤ n) (bits : 16*r+3+w ≤ n)
    (q : Int) (c : List Int) (nz : q ≠ 0) (len : c.length = r)
    (rule : ∀ i, i+r < n → q * (forcing false x (i+r) : Int) =
      dot c (fun j => forcing false x (i+j))) :
    ∀ i, q * (forcing false x (i+r) : Int) = dot c (fun j => forcing false x (i+j)) := by
  have all := all_lengths x w n r width square bits ⟨q,c,nz,len,rule⟩
  have more (t : Nat) : ∀ i, i+r < n+t → q * (forcing false x (i+r) : Int) =
      dot c (fun j => forcing false x (i+j)) := by
    induction t with
    | zero => exact rule
    | succ t ih => exact extend _ (n+t) r r q c len ih (all _) (by omega)
  exact fun i => more (i+r+1) i (by omega)

theorem finite_repeat (x w n r : Nat) (width : x < 2^w)
    (square : (r+1)*(r+1) ≤ n) (bits : 16*r+3+w ≤ n)
    (h : Recurs (forcing false x) r n) : Repeats false x :=
  (bounded_iff_repeat _ _).mp ⟨r, all_lengths x w n r width square bits h⟩

/-- With a fixed seed the linear test becomes redundant at large n. -/
private theorem absorb (w n r : Nat) (large : 2*(515+w) ≤ n)
    (square : (r+1)*(r+1) ≤ n) : 16*r+3+w ≤ n := by
  by_cases small : r ≤ 32
  · omega
  have le := Nat.mul_le_mul (show 32 ≤ r+1 by omega) (show r ≤ r+1 by omega)
  omega

/-- An isolated prefix at or below this threshold already settles
repetition. No quantitative lower bound on growth is needed. -/
theorem square_iff_repeat (x : Nat) :
    (∀ N, ∃ n ≥ N, ∃ r, (r+1)*(r+1) ≤ n ∧ Recurs (forcing false x) r n) ↔
      Repeats false x := by
  constructor
  · intro cheap
    obtain ⟨n,large,r,sq,h⟩ := cheap (2*(515+x))
    exact finite_repeat x x n r Nat.lt_two_pow_self sq (absorb x n r large sq) h
  · intro rep N
    obtain ⟨r,all⟩ := (bounded_iff_repeat _ _).mpr rep
    exact ⟨N+(r+1)*(r+1), Nat.le_add_right _ _, r, Nat.le_add_left _ _, all _⟩

/-- The deficit n−r of the least order is large. At a jump, the
previous order is exactly this deficit. Were it too small, it would
already have been valid forever. Between jumps the deficit grows. -/
theorem upper (x w n r : Nat) (width : x < 2^w) (least : Least (forcing false x) r n) :
    n ≤ (n-r+1)*(n-r+1) ∨ n ≤ 16*(n-r)+3+w := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    obtain ⟨s,prior⟩ := least_exists (forcing false x) n
    have le := prior.2 r (restrict _ _ _ _ least.1 (Nat.le_succ n))
    rcases Nat.eq_or_lt_of_le le with eq | rise
    · subst r
      have sn : s ≤ n := prior.2 n
        ⟨1,List.replicate n 0,by decide,by simp,fun i hi => False.elim (by omega)⟩
      rw [show n+1-s+1 = (n-s+1)+1 by omega]
      rcases ih s prior with h | h
      · left
        rw [Nat.succ_mul, Nat.mul_succ]
        omega
      · right; omega
    · have jump := exact_jump _ _ _ _ prior least rise
      rw [show n+1-r = s by omega]
      by_cases fits : (s+1)*(s+1) ≤ n
      · by_cases room : 16*s+3+w ≤ n
        · have stuck := all_lengths x w n s width fits room prior.1 (n+1)
          exact False.elim (Nat.not_le_of_lt rise (least.2 s stuck))
        · omega
      · omega

/-- For large n the least order r is at most n+1−√n for every seed,
and it exceeds √n−1 unless the orbit repeats. -/
theorem two_sided (x w n r : Nat) (width : x < 2^w) (large : 2*(515+w) ≤ n)
    (least : Least (forcing false x) r n) :
    n ≤ (n-r+1)*(n-r+1) ∧ (¬ Repeats false x → n < (r+1)*(r+1)) := by
  constructor
  · rcases upper x w n r width least with h | h
    · exact h
    · by_cases small : n-r ≤ 32
      · omega
      have prod := Nat.mul_le_mul (show 32 ≤ n-r+1 by omega) (show n-r ≤ n-r+1 by omega)
      omega
  · intro nr
    apply Nat.lt_of_not_ge
    intro sq
    exact nr (finite_repeat x w n r width sq (absorb w n r large sq) least.1)

/-- Every sequence of natural numbers has a prefix at or below half
rational recurrence order in every interval [N,2N]. -/
theorem half_in_each_band (b : Nat → Nat) (N : Nat) :
    ∃ n, N ≤ n ∧ n ≤ 2*N ∧ ∃ r, 2*r ≤ n ∧ Recurs b r n := by
  apply Classical.byContradiction
  intro no
  obtain ⟨r,least⟩ := least_exists b N
  have le : r ≤ N := least.2 N
    ⟨1,List.replicate N 0,by decide,by simp,fun i hi => False.elim (by omega)⟩
  have bound (t : Nat) (ht : t ≤ N) : ∃ s ≤ N, Least b s (N+t) := by
    induction t with
    | zero => exact ⟨r,le,least⟩
    | succ t ih =>
      obtain ⟨s,small,prior⟩ := ih (by omega)
      have high : N+t < 2*s := Nat.lt_of_not_ge (fun h =>
        no ⟨N+t,by omega,by omega,s,h,prior.1⟩)
      obtain ⟨k,new⟩ := least_exists b (N+t+1)
      have cmp := new.2 _ (upper_jump _ _ _ prior)
      exact ⟨k,by omega,new⟩
  obtain ⟨s,small,h⟩ := bound N (Nat.le_refl _)
  exact no ⟨N+N,by omega,by omega,s,by omega,h.1⟩

end CollatzOrderBounds
