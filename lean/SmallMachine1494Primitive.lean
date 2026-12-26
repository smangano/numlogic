import SmallMachine1494Separation

/-!
# Primitive substitutions in the 1494 stream test

Formalize the standard uniform recurrence argument for a coded fixed
point (cf. Durand, arXiv:0807.3322, Definition 3). Only the starting
letter must occur in a common power of the images, and image lengths
may vary. Apply row separation to either convention for the leading bit.
-/

namespace SmallMachine1494Primitive
open SmallMachineSlow SmallMachine1494Loop SmallMachine1494Stream
open SmallMachine1494Separation

variable {p : Nat} (h : Fin p → List (Fin p))

def power : Nat → List (Fin p) → List (Fin p)
  | 0, w => w
  | n+1, w => power n (w.flatMap h)

private theorem append (n : Nat) (u v : List (Fin p)) :
    power h n (u ++ v) = power h n u ++ power h n v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => rw [power,power,power,List.flatMap_append,ih]

private theorem compose (i j : Nat) (w : List (Fin p)) :
    power h (i+j) w = power h j (power h i w) := by
  induction i generalizing w with
  | zero => rw [Nat.zero_add,power]
  | succ i ih => rw [Nat.succ_add,power,ih,power]

private theorem blocks (n : Nat) (w : List (Fin p)) :
    power h n w = w.flatMap (fun b => power h n [b]) := by
  induction w with
  | nil => induction n <;> simp_all [power]
  | cons b w ih =>
    rw [← List.singleton_append,append,ih,List.flatMap_append]
    simp

/-- Look for the marked word in the first complete image starting at
or after t. At most one partial and one complete image are needed. -/
private theorem locate {α : Type} (f : α → List α) (v : List α) (B : Nat)
    (pos : 0 < v.length) (cover : ∀ b, ∃ u w, f b = u ++ v ++ w)
    (size : ∀ b, (f b).length ≤ B) (s : List α) (t : Nat) (ht : t < s.length) :
    ∃ u w, s.flatMap f = u ++ v ++ w ∧ t ≤ u.length ∧ u.length ≤ t+2*B ∧
      (t = 0 → u.length ≤ B) := by
  induction s generalizing t with
  | nil => simp at ht
  | cons b s ih =>
    obtain ⟨l,r,e⟩ := cover b
    have bounds := size b
    have len : (f b).length = l.length + v.length + r.length := by
      rw [e,List.length_append,List.length_append]
    rw [List.flatMap_cons]
    by_cases z : t = 0
    · exact ⟨l,r ++ s.flatMap f, by rw [e,List.append_assoc (l ++ v)], by omega,
        by omega,by omega⟩
    rw [List.length_cons] at ht
    obtain ⟨u,w,eq,lo,hi,base⟩ := ih (t-(f b).length) (by omega)
    refine ⟨f b ++ u,w,by rw [eq]; simp only [List.append_assoc],?_⟩
    rw [List.length_append]
    omega

variable {z : Sequence}

/-- A coding of unbounded seed powers, with a common return time to
the seed letter. Primitivity implies this last condition. -/
structure Generated (z : Sequence) (a : Fin p) (c : Fin p → Bit) : Prop where
  long : ∀ n, ∃ k, n ≤ (power h k [a]).length
  coded : ∀ k i, i < (power h k [a]).length →
    ((power h k [a]).map c)[i]? = some (z i)
  returns : ∃ r, ∀ b, a ∈ power h r [b]

variable {h} {a : Fin p} {c : Fin p → Bit}

theorem uniform (g : Generated h z a c) : Uniform z := by
  intro l n
  obtain ⟨k,hk⟩ := g.long (l+n+1)
  obtain ⟨r,hr⟩ := g.returns
  let v := power h k [a]
  let f := fun b => power h (r+k) [b]
  have cover (b) : ∃ u w, f b = u ++ v ++ w := by
    obtain ⟨s,t,e⟩ := List.mem_iff_append.mp (hr b)
    refine ⟨power h k s,power h k t,?_⟩
    unfold f v
    rw [compose,e,← List.singleton_append,append,append,List.append_assoc]
  let lengths := (List.finRange p).map (fun b => (f b).length)
  have mem (b) : (f b).length ∈ lengths := List.mem_map.mpr ⟨b,List.mem_finRange _,rfl⟩
  let B := lengths.max (List.ne_nil_of_mem (mem a))
  have size (b) : (f b).length ≤ B := List.le_max_of_mem (mem b)
  refine ⟨2*B+l,fun t => ?_⟩
  obtain ⟨j,hj⟩ := g.long (t+1)
  change l+n+1 ≤ v.length at hk
  obtain ⟨u,w,e,lo,hi,_⟩ := locate f v B (by omega) cover size (power h j [a]) t hj
  have split : power h (j+(r+k)) [a] = u ++ v ++ w := by
    rw [compose,blocks h (r+k)]
    exact e
  refine ⟨u.length+l-t,by omega,fun m lt => ?_⟩
  rw [show t+(u.length+l-t)+m = u.length+(l+m) by omega]
  have first := g.coded k (l+m) (by change l+m < v.length; omega)
  have second := g.coded (j+(r+k)) (u.length+(l+m)) (by
    rw [split,List.length_append,List.length_append]; omega)
  rw [split,List.append_assoc,List.map_append,List.map_append,
    List.getElem?_append_right (by simp), List.length_map,Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [List.length_map]; omega)] at second
  exact Option.some.inj (first.symm.trans second)

theorem tail {u : Sequence} (h : Uniform u) : Uniform (fun i => u (1+i)) := by
  intro a n
  obtain ⟨r,rep⟩ := h (1+a) n
  refine ⟨r,fun t => ?_⟩
  obtain ⟨k,le,e⟩ := rep (1+t)
  exact ⟨k,le,fun m lt => by simpa only [Nat.add_assoc] using e m lt⟩

theorem generated_separated {x : Rows} {q : Labels} (s : Stream x q)
    (g : Generated h z a c) (convention : x 0 = z ∨ x 0 = (fun i => z (1+i)))
    {i j : Nat} (lt : i < j) : ∃ m, ∀ a b, ¬ Match (x j) (x i) a b m := by
  apply separated s _ lt
  cases convention with
  | inl e => rw [e]; exact uniform g
  | inr e => rw [e]; exact tail (uniform g)

end SmallMachine1494Primitive
