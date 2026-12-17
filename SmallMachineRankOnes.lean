import SmallMachineRankCore

/-!
# Pumping a run of ones below a fixed high prefix

In a low-bit-first scan, once the shorter word has ended, a run of
ones is unary. We apply the short-name theorem to this unary
reader to find a loop, then use arithmetic to identify the new words.
-/

namespace SmallMachineRank
open SmallMachineRegular SmallMachineU.EnvelopeLower

/-- Keep exactly w columns even if the high ones are still absent. -/
private def columns (c w : Nat) : List Bool :=
  List.ofFn (fun i : Fin w => (2^w-c).testBit i)

private theorem columns_next {w c : Nat} (hc : 0 < c) (h : c ≤ 2^w) :
    columns c (w+1) = columns c w ++ [true] := by
  have lt : 2^w-c < 2^w := by omega
  have eq : 2^(w+1)-c = 2^w * 1 + (2^w-c) := by
    rw [Nat.pow_succ]
    omega
  unfold columns
  rw [List.ofFn_succ_last,eq]
  congr 1
  · apply congrArg List.ofFn
    funext i
    rw [Nat.testBit_two_pow_mul_add _ lt, Fin.val_castSucc, if_pos i.isLt]
  · rw [Nat.testBit_two_pow_mul_add _ lt, Fin.val_last, if_neg (Nat.lt_irrefl _),Nat.sub_self]
    rfl

private theorem width_exact (w x : Nat) (lo : 2^w ≤ x) (hi : x < 2^(w+1)) :
    width x = w+1 := by
  induction w generalizing x with
  | zero =>
    have : x = 1 := by omega
    rw [this]
    exact (width_one (by decide)).mpr rfl
  | succ w ih =>
    have := Nat.two_pow_pos (w+1)
    rw [width,if_neg (by omega)]
    rw [Nat.pow_succ] at lo hi
    rw [ih (x/2) (by omega) (by omega)]

private theorem columns_word {w c : Nat} (hc : 0 < c) (h : c ≤ 2^w) :
    bits (2^(w+1)-c) = columns c (w+1) := by
  have hx : width (2^(w+1)-c) = w+1 := by
    apply width_exact
    · rw [Nat.pow_succ]; omega
    · omega
  unfold bits columns
  rw [hx]

private theorem width_join {A : Nat} (pos : 0 < A) (w b : Nat) (lt : b < 2^w) :
    width (2^w*A+b) = w + width A := by
  induction w generalizing b with
  | zero => simp [show b = 0 by omega]
  | succ w ih =>
    have := Nat.mul_pos (Nat.two_pow_pos (w+1)) pos
    rw [width,if_neg (by omega),Nat.pow_succ',Nat.mul_assoc,
        show (2 * (2^w*A)+b)/2 = 2^w*A+b/2 by omega]
    rw [Nat.pow_succ] at lt
    rw [ih (b/2) (by omega)]
    omega

private theorem split_word {w c H : Nat} (hc : 0 < c) (hH : 0 < H) (h : c ≤ 2^w) :
    bits (H*2^(w+1)-c) = columns c (w+1) ++ bits (H-1) := by
  by_cases one : H = 1
  · have empty : bits 0 = [] := List.eq_nil_of_length_eq_zero (by rw [bits_length,width,if_pos rfl])
    rw [one,Nat.one_mul,columns_word hc h,Nat.sub_self,empty,List.append_nil]
  have lt : 2^(w+1)-c < 2^(w+1) := by
    have := Nat.two_pow_pos (w+1)
    omega
  have eq : H*2^(w+1)-c = 2^(w+1)*(H-1) + (2^(w+1)-c) := by
    rw [Nat.mul_comm H,Nat.mul_sub_left_distrib,Nat.mul_one]
    have := Nat.mul_le_mul_left (2^(w+1)) (show 1 ≤ H by omega)
    rw [Nat.mul_one] at this
    have : 2^w ≤ 2^(w+1) := by rw [Nat.pow_succ]; omega
    omega
  unfold bits columns
  rw [eq,width_join (by omega) _ _ lt,List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext i
    rw [Nat.testBit_two_pow_mul_add _ lt,Fin.val_castLE,if_pos i.isLt]
  · apply congrArg List.ofFn
    funext i
    rw [Nat.testBit_two_pow_mul_add _ lt,Fin.val_natAdd,if_neg (by omega),
        Nat.add_sub_cancel_left]

/-- Once the first word has ended, only padding remains on that track. -/
theorem scan_after_shorter {q : Nat} (D : DFA Bool q) (s : Fin q) (l r z : List Bool)
    (h : l.length ≤ r.length) :
    scan D s l (r ++ z) = scan D (scan D s l r) [] z := by
  induction l generalizing s r with
  | nil => simp [scan,List.foldl_append]
  | cons b l ih =>
    cases r with
    | nil => simp at h
    | cons d r =>
      simp only [List.cons_append,scan]
      exact ih _ _ (by simpa using h)

/-- The trajectory of a unary reader at time q has occurred before q.
Use short_name with a unary first word and an empty second word. -/
theorem unary_loop {q : Nat} (f : Nat → Fin q) (g : Fin q → Fin q)
    (step : ∀ i, f (i+1) = g (f i)) : ∃ r, r < q ∧ f r = f q := by
  let A : DFA Unit q := ⟨f 0,fun s _ _ => g s,fun s => s = f q⟩
  have run (l : List Unit) (i : Nat) :
      l.foldl (fun s _ => g s) (f i) = f (i + l.length) := by
    induction l generalizing i with
    | nil => rfl
    | cons x l ih =>
      rw [List.foldl_cons,← step,ih,List.length_cons,show i+1+l.length = i+(l.length+1) by omega]
  have z : width 0 = 0 := by rw [width,if_pos rfl]
  have read (l : List Unit) : A.Accepts l 0 ↔ f l.length = f q := by
    have empty : bits 0 = [] := List.eq_nil_of_length_eq_zero (by rw [bits_length,z])
    unfold DFA.Accepts
    rw [empty]
    have e : scan A A.init l [] = f l.length := by
      have h := run l 0
      rw [Nat.zero_add] at h
      cases l <;> exact h
    rw [e]
  obtain ⟨l,a,b⟩ := short_name A 0 (List.replicate q ())
    ((read _).mpr (by rw [List.length_replicate]))
  rw [z,Nat.zero_add] at b
  exact ⟨l.length,b,(read l).mp a⟩

/-- Every deterministic unary trajectory repeats its state at time q
arbitrarily late, where q is its number of states. -/
theorem unary_many {q : Nat} (f : Nat → Fin q) (g : Fin q → Fin q)
    (step : ∀ i, f (i+1) = g (f i)) (N : Nat) :
    ∃ j, q ≤ j ∧ N ≤ j ∧ f j = f q := by
  obtain ⟨r,lt,e⟩ := unary_loop f g step
  have shift (i : Nat) : f (q+i) = f (r+i) := by
    induction i with
    | zero => exact e.symm
    | succ i ih => rw [← Nat.add_assoc,← Nat.add_assoc,step,step,ih]
  induction N with
  | zero => exact ⟨q,Nat.le_refl _,Nat.zero_le _,rfl⟩
  | succ N ih =>
    obtain ⟨j,hj,hn,eq⟩ := ih
    refine ⟨q+(j-r),by omega,by omega,?_⟩
    rw [shift,show r+(j-r) = j by omega,eq]

/-- A run of at least q ones beyond the first word can be extended to
arbitrarily large widths while preserving both the prefix H-1 above
that run and the distance c from H times a power of two. -/
theorem pump_middle {q : Nat} (D : DFA Bool q) {u w c H : Nat}
    (_hu : 0 < u) (hc : 0 < c) (hH : 0 < H)
    (small : c * 2^q ≤ 2^w) (gap : width u + q ≤ w)
    (acc : D.Accepts (bits u) (H*2^w-c)) (N : Nat) :
    ∃ W : Nat, N ≤ W ∧ D.Accepts (bits u) (H*2^W-c) := by
  let a := w-q
  have ha : a+q = w := by unfold a; omega
  have enough (i : Nat) : c ≤ 2^(a+i) := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right a i))
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos q)
    rw [← Nat.pow_add,ha]
    exact small
  let f := fun i => scan D D.init (bits u) (columns c (a+i))
  let g := fun s => D.step s none (some true)
  have step (i : Nat) : f (i+1) = g (f i) := by
    unfold f g
    rw [← Nat.add_assoc,columns_next hc (enough i)]
    rw [scan_after_shorter D D.init _ _ [true] (by rw [bits_length,columns,List.length_ofFn]; omega)]
    rfl
  have word (i : Nat) (hi : 0 < i) :
      D.Accepts (bits u) (H*2^(a+i)-c) ↔
        D.final (scan D (f i) [] (bits (H-1))) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    unfold DFA.Accepts f
    rw [Nat.succ_eq_add_one,← Nat.add_assoc,split_word hc hH (enough j),scan_after_shorter]
    rw [bits_length,columns,List.length_ofFn]
    omega
  have hq := D.init.isLt
  obtain ⟨j,ge,le,e⟩ := unary_many f g step N
  refine ⟨a+j,by omega,(word j (by omega)).mpr ?_⟩
  rw [e,← word q (by omega),ha]
  exact acc

/-- When H=1 the pumped run reaches the very top of the word. -/
theorem pump_ones {q : Nat} (D : DFA Bool q) {u w c : Nat}
    (hu : 0 < u) (hc : 0 < c) (small : c * 2^q ≤ 2^w) (gap : width u + q ≤ w)
    (acc : D.Accepts (bits u) (2^w-c)) (N : Nat) :
    ∃ W : Nat, N ≤ W ∧ D.Accepts (bits u) (2^W-c) := by
  simpa only [Nat.one_mul] using
    pump_middle D hu hc (H:=1) (by decide) small gap (by simpa using acc) N

/-- Expose a specified run starting after the low a digits. Inserting
more ones there preserves both parts outside it, including the leading bit. -/
theorem expandable_ones {H c a v q : Nat} (hH : 0 < H) (hc : 0 < c)
    (small : c ≤ 2^a) (hq : 0 < q) (room : a + q ≤ v) :
    ∃ u w : List Bool, u.length = a ∧ ∀ j : Nat,
      bits (H*2^(v+j)-c) = (u ++ List.replicate (q+j) true) ++ w := by
  have enough (n : Nat) (h : a ≤ n) : c ≤ 2^n :=
    Nat.le_trans small (Nat.pow_le_pow_right (by decide) h)
  have more (n m : Nat) (h : a ≤ n) :
      columns c (n+m) = columns c n ++ List.replicate m true := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc,columns_next hc (enough _ (by omega)),ih,
          List.replicate_succ',List.append_assoc]
  refine ⟨columns c a,List.replicate (v-(a+q)) true ++ bits (H-1),
    by rw [columns,List.length_ofFn],?_⟩
  intro j
  rw [show v+j = v+j-1+1 by omega,split_word hc hH (enough _ (by omega)),
      show v+j-1+1 = a+(q+j)+(v-(a+q)) by omega,
      more (a+(q+j)) _ (by omega),more a _ (by omega),List.append_assoc]

end SmallMachineRank
