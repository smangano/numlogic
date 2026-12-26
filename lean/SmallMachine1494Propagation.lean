import SmallMachine1494Swap

/-!
# Bit rows and the first disagreement on 1494

Claude's bit rule and propagation argument (MESSAGE_BOARD.md, 26 December
2026, 21:53 UTC, points 2 and 3). Ticks are indexed by naturals. Placing
the disagreement at t+1 gives it a predecessor, including at the seam of
a periodic word by taking the next copy. No bound on the period is used.
-/

namespace SmallMachine1494Propagation
open ScannerDuality (steps)
open SmallMachineSlow (State Bit)
open SmallMachine1494BoundaryInvariant

/-- Three bits from top to bottom, followed by the next two lower bits. -/
def Rule (v u w : Bool) (u' w' : Bool) : Prop := v = (u' ^^ (w' && (u || w)))

instance (v u w u' w' : Bool) : Decidable (Rule v u w u' w') := by
  unfold Rule
  infer_instance

/-- The input bit at height h at tick t. -/
def bit (x h t : Nat) : Bool := (steps M.tick x t).testBit h

def asBool (b : Bit) : Bool := decide (b.val = 1)

theorem bit_decode (x h t : Nat) : bit x h t = asBool (decode (column x h t)) := by
  rw [bit,Nat.testBit_eq_decide_div_mod_eq,decode_column]
  rfl

/-- A column's emission becomes the next input one bit lower. -/
theorem bit_emit (x h t : Nat) :
    bit x h (t+1) = asBool (column x (h+1) t).2 := by
  rw [bit_decode,column_succ]
  rfl

/-- The a swaps in the four-pattern theorem are precisely the ones
that flip the emitted bit. -/
theorem swapA_flip {x h t l : Nat} (a : SmallMachine1494Swap.SwapA
    (column x (h+1) t) (column x (h+1) (t+l))) :
    bit x h (t+1) ≠ bit x h (t+1+l) := by
  rw [show t+1+l = t+l+1 by omega,bit_emit,bit_emit]
  rcases a with ⟨i,j⟩ | ⟨i,j⟩ <;> rw [i,j] <;> decide

theorem swapB_same {x h t l : Nat} (b : SmallMachine1494Swap.SwapB
    (column x (h+1) t) (column x (h+1) (t+l))) :
    bit x h (t+1) = bit x h (t+1+l) := by
  rw [show t+1+l = t+l+1 by omega,bit_emit,bit_emit]
  rcases b with ⟨i,j⟩ | ⟨i,j⟩ <;> rw [i,j] <;> rfl

/-- The scanner table at the bottom, middle and top of the rule. The
state entering the bottom row is free. The emissions at the middle and
top rows are the next inputs at the bottom and middle respectively. -/
theorem column_rule (c : Column) (t : Nat) :
    Rule (asBool (decode (up (up c) t))) (asBool (decode (up c t)))
      (asBool (decode (c t))) (asBool (decode (up c (t+1)))) (asBool (decode (c (t+1)))) := by
  have table : ∀ (q : State) (w w' u' : Bit),
      let r := M.next q w
      let u := decode (r,w')
      Rule (asBool (decode (M.next r u,u'))) (asBool u) (asBool w)
        (asBool u') (asBool w') := by decide +kernel
  exact table (c t).1 (decode (c t)) (decode (c (t+1))) (decode (up c (t+1)))

theorem bit_rule (x h t : Nat) :
    Rule (bit x (h+2) t) (bit x (h+1) t) (bit x h t)
      (bit x (h+1) (t+1)) (bit x h (t+1)) := by
  simp only [bit_decode, column_succ x (h+1), column_succ x h]
  exact column_rule (column x h) t

/-- Claude’s local wall law (board, 22:10 UTC). If three consecutive
bits agree now and the middle bit differs next tick, the bit below must
differ then too. No hypothesis about the other ticks is needed. -/
theorem wall {x y h t : Nat} (v : bit x (h+2) t = bit y (h+2) t)
    (u : bit x (h+1) t = bit y (h+1) t) (w : bit x h t = bit y h t)
    (flip : bit x (h+1) (t+1) ≠ bit y (h+1) (t+1)) :
    bit x h (t+1) ≠ bit y h (t+1) := by
  intro same
  have a := bit_rule x h t
  rw [v,u,w,same] at a
  apply flip
  have cancel : ∀ v u w x y z : Bool, Rule v u w x z → Rule v u w y z → x = y := by
    decide +kernel
  exact cancel _ _ _ _ _ _ a (bit_rule y h t)

/-- At bit zero the entering state is A. The fictitious bit below at
the next tick equals the current bit zero, so its current value is free. -/
theorem bottom_rule (x t : Nat) (b : Bool) :
    Rule (bit x 1 t) (bit x 0 t) b (bit x 0 (t+1)) (bit x 0 t) := by
  have table : ∀ (u u' : Bit) (w : Bool),
      Rule (asBool (decode (M.next 0 u,u'))) (asBool u) w (asBool u') (asBool u) := by
    decide +kernel
  simp only [bit_decode,column_succ x 0]
  exact table (decode (column x 0 t)) (decode (column x 0 (t+1))) b

/-- The two tracks have the same two upper rows a and v. We compare
u against U and ask what must happen below in w and W. -/
structure Rows (a v u w U W : Nat → Bool) : Prop where
  upper : ∀ t, Rule (a t) (v t) (u t) (v (t+1)) (u (t+1))
  upper' : ∀ t, Rule (a t) (v t) (U t) (v (t+1)) (U (t+1))
  lower : ∀ t, Rule (v t) (u t) (w t) (u (t+1)) (w (t+1))
  lower' : ∀ t, Rule (v t) (U t) (W t) (U (t+1)) (W (t+1))

namespace Rows
variable {a v u w U W : Nat → Bool}

theorem symm (p : Rows a v u w U W) : Rows a v U W u w :=
  ⟨p.upper',p.upper,p.lower',p.lower⟩

/-- Orient the flip with the 1 on the first track. The product in the
upper rule must vanish. This forces 11 below the 1 and excludes 11
below the 0. -/
theorem forced (p : Rows a v u w U W) (t : Nat)
    (one : u (t+1) = true) (zero : U (t+1) = false) :
    v t = false ∧ u t = false ∧ w t = true ∧ w (t+1) = true ∧
      ¬ (W t = true ∧ W (t+1) = true) := by
  have top : ∀ a v u U v' : Bool, Rule a v u v' true → Rule a v U v' false →
      v = false ∧ u = false := by decide +kernel
  have left : ∀ w w' : Bool, Rule false false w true w' →
      w = true ∧ w' = true := by decide +kernel
  have right : ∀ U W W' : Bool, Rule false U W false W' →
      ¬ (W = true ∧ W' = true) := by decide +kernel
  have l := p.upper t
  have r := p.upper' t
  rw [one] at l
  rw [zero] at r
  obtain ⟨hv,hu⟩ := top _ _ _ _ _ l r
  have s := p.lower t
  have d := p.lower' t
  rw [hv,hu,one] at s
  rw [hv,zero] at d
  exact ⟨hv,hu,(left _ _ s).1,(left _ _ s).2,right _ _ _ d⟩

private theorem orientations {b c : Bool} (h : b ≠ c) :
    (b = true ∧ c = false) ∨ (c = true ∧ b = false) := by
  cases b <;> cases c <;> simp_all

/-- Every flip forces another flip directly below or one tick earlier. -/
theorem propagate (p : Rows a v u w U W) (t : Nat) (h : u (t+1) ≠ U (t+1)) :
    w t ≠ W t ∨ w (t+1) ≠ W (t+1) := by
  by_cases e : w t = W t
  · right
    intro f
    rcases orientations h with ⟨b,c⟩ | ⟨b,c⟩
    · obtain ⟨_,_,i,j,k⟩ := p.forced t b c
      exact k ⟨e.symm.trans i,f.symm.trans j⟩
    · obtain ⟨_,_,i,j,k⟩ := p.symm.forced t b c
      exact k ⟨e.trans i,f.trans j⟩
  · exact Or.inl e

private theorem adjacent_ordered (p : Rows a v u w U W) (t : Nat)
    (one : u (t+1) = true) (zero : U (t+1) = false) (h : u (t+2) ≠ U (t+2)) :
    w t ≠ W t ∧ w (t+1) = W (t+1) ∧ w (t+2) ≠ W (t+2) := by
  obtain ⟨_,_,i,j,k⟩ := p.forced t one zero
  rcases orientations h with ⟨b,c⟩ | ⟨b,c⟩
  · have z := (p.forced (t+1) b c).2.1
    rw [one] at z
    contradiction
  · obtain ⟨_,_,m,n,r⟩ := p.symm.forced (t+1) b c
    exact ⟨fun e => k ⟨e.symm.trans i,m⟩, j.trans m.symm, fun e => r ⟨j,e.trans n⟩⟩

/-- For aa the two forced pairs overlap. The 1 changes sides, so the
common tick agrees and both outer ticks differ. -/
theorem adjacent (p : Rows a v u w U W) (t : Nat)
    (h : u (t+1) ≠ U (t+1)) (k : u (t+2) ≠ U (t+2)) :
    w t ≠ W t ∧ w (t+1) = W (t+1) ∧ w (t+2) ≠ W (t+2) := by
  rcases orientations h with ⟨b,c⟩ | ⟨b,c⟩
  · exact p.adjacent_ordered t b c k
  · obtain ⟨i,j,m⟩ := p.symm.adjacent_ordered t b c k.symm
    exact ⟨i.symm,j.symm,m.symm⟩

/-- For aba the forced pairs are disjoint. Each contains a flip. -/
theorem separated (p : Rows a v u w U W) (t : Nat)
    (h : u (t+1) ≠ U (t+1)) (k : u (t+3) ≠ U (t+3)) :
    (w t ≠ W t ∨ w (t+1) ≠ W (t+1)) ∧
    (w (t+2) ≠ W (t+2) ∨ w (t+3) ≠ W (t+3)) :=
  ⟨p.propagate t h,p.propagate (t+2) k⟩

end Rows

/-- Two agreeing bit rows determine every higher row. -/
theorem agree_above {x y h : Nat} (lo : bit x h = bit y h)
    (hi : bit x (h+1) = bit y (h+1)) (k : Nat) :
    bit x (h+k) = bit y (h+k) ∧ bit x (h+k+1) = bit y (h+k+1) := by
  induction k with
  | zero => exact ⟨lo,hi⟩
  | succ k ih =>
    refine ⟨ih.2,?_⟩
    funext t
    have r := bit_rule x (h+k) t
    rw [ih.1,ih.2] at r
    exact Eq.trans r (Eq.symm (bit_rule y (h+k) t))

/-- The abstract propagation lemmas apply to any two integer orbits
that agree on the two rows immediately above the flip. -/
theorem Rows.of_orbits {x y h : Nat} (v : bit x (h+2) = bit y (h+2))
    (a : bit x (h+3) = bit y (h+3)) :
    Rows (bit x (h+3)) (bit x (h+2)) (bit x (h+1)) (bit x h)
      (bit y (h+1)) (bit y h) := by
  refine ⟨bit_rule x (h+1),?_,bit_rule x h,?_⟩
  · rw [v,a]
    exact bit_rule y (h+1)
  · rw [v]
    exact bit_rule y h

theorem bit_shift (x l h t : Nat) : bit (steps M.tick x l) h t = bit x h (t+l) := by
  rw [bit,bit,← ScannerDuality.steps_add,Nat.add_comm l t]

theorem bit_repeats {x h l : Nat} (e : Repeats (column x h) l) (t : Nat) :
    bit x h (t+l) = bit x h t := by
  rw [bit_decode,bit_decode,e]

/-- A repeating emission fixes the inputs one bit lower from tick 1.
Periodicity of the lower column covers tick 0 as well. -/
theorem bit_repeats_below {x h l : Nat} (cy : Cyclic (column x h))
    (e : Repeats (column x (h+1)) l) (t : Nat) : bit x h (t+l) = bit x h t := by
  obtain ⟨p,pos,r⟩ := cy
  have next (s : Nat) : bit x h (s+l+1) = bit x h (s+1) := by
    rw [bit_emit,bit_emit,e]
  simpa only [show t+p-1+l+1 = t+l+p by omega,show t+p-1+1 = t+p by omega,
    bit_repeats r] using next (t+p-1)

/-- For comparison to a time shift, one repeating scanner column
supplies both shared bit rows. At the first differing column h+2,
the a swaps give flips in bit h+1 by `swapA_flip`. -/
theorem Rows.of_lag {x h l : Nat} (cy : Cyclic (column x (h+2)))
    (e : Repeats (column x (h+3)) l) :
    Rows (bit x (h+3)) (bit x (h+2)) (bit x (h+1)) (bit x h)
      (fun t => bit x (h+1) (t+l)) (fun t => bit x h (t+l)) := by
  have shift (i : Nat) : bit (steps M.tick x l) i = fun t => bit x i (t+l) :=
    funext (bit_shift x l i)
  rw [← shift,← shift]
  apply Rows.of_orbits
  · rw [shift]
    exact funext fun t => (bit_repeats_below cy e t).symm
  · rw [shift]
    exact funext fun t => (bit_repeats e t).symm

/-- At an actual a swap, at least one of the two bits below differs
at the same lag. -/
theorem swapA_propagate {x h l t : Nat} (cy : Cyclic (column x (h+2)))
    (e : Repeats (column x (h+3)) l)
    (a : SmallMachine1494Swap.SwapA (column x (h+2) t) (column x (h+2) (t+l))) :
    bit x h t ≠ bit x h (t+l) ∨ bit x h (t+1) ≠ bit x h (t+1+l) :=
  (Rows.of_lag cy e).propagate t (swapA_flip a)

end SmallMachine1494Propagation
