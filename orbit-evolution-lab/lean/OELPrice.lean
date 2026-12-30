import SmallMachineBound
import SmallMachineGrowth

/-!
# Replay a finite-state price found by OEL

This is the M14 pricing argument with the scanner decomposition of
SmallMachineCost. At a cut, measure the difference of the *remaining*
canonical prices. A zero remaining output makes the next lower bit
potentially the final bit, so the table checks that case separately.
Credits are signed. An empty list rules out that kind of suffix.
-/

namespace OELPrice
open SmallMachineSlow SmallMachineBound SmallMachineGrowth SmallMachinePump

structure Reader where
  dest : List Nat
  charges : List Nat
  fees : List Nat

def advance (r : Reader) (a b : Nat) := r.dest.getD (2*a+b) 0
def pay (r : Reader) (a b : Nat) := r.charges.getD (2*a+b) 1

def price (r : Reader) (a x : Nat) : Nat :=
  if x = 0 then r.fees.getD a 0
  else pay r a (x%2) + price r (advance r a (x%2)) (x/2)
termination_by x
decreasing_by omega

theorem price_step (r : Reader) (a x : Nat) (hx : 0 < x) :
    price r a x = pay r a (x%2) + price r (advance r a (x%2)) (x/2) := by
  rw [price, if_neg (Nat.ne_of_gt hx)]

/-- Read a fixed-length low prefix, counting even its high zeros. -/
def takePrice (r : Reader) : Nat → Nat → Nat → Nat × Nat
  | 0, a, _ => (a, 0)
  | k+1, a, p =>
    let y := takePrice r k (advance r a (p%2)) (p/2)
    (y.1, pay r a (p%2) + y.2)

theorem take_eq (r : Reader) (k a p x : Nat) (hp : p < 2^k) (hx : 0 < x) :
    price r a (p + 2^k*x) =
      (takePrice r k a p).2 + price r (takePrice r k a p).1 x := by
  induction k generalizing a p with
  | zero =>
    have : p = 0 := by simpa using hp
    simp [this,takePrice]
  | succ k ih =>
    rw [Nat.pow_succ] at hp
    rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc]
    have pos := Nat.mul_pos (Nat.two_pow_pos k) hx
    rw [price_step r a _ (by omega), show (p+2*(2^k*x))%2 = p%2 by omega,
      show (p+2*(2^k*x))/2 = p/2+2^k*x by omega, ih _ _ (by omega), takePrice]
    simp [Nat.add_assoc]

structure Node where
  wires : List State
  a : Nat
  t : Nat
  zero : List Int
  pos : List Int

def Node.cap (p : Node) (y : Nat) := if y = 0 then p.zero else p.pos

def Bound (r : Reader) (p : Node) (x y : Nat) : Prop :=
  ∃ w ∈ p.cap y, (price r p.t y : Int) ≤ w + price r p.a x

instance (r : Reader) (p : Node) (x y : Nat) : Decidable (Bound r p x y) := by
  unfold Bound; infer_instance

/-- With a positive high output, the emitted bit is charged as usual.
If the high output is zero, replace its empty-word fee by the price
of the emitted digit, which may itself represent the empty word. -/
def Edge (c : Nat) (r : Reader) (p : Node) (b : Nat) (q : Node) : Prop :=
  let d := (feed c p.wires b).2
  q.wires = (feed c p.wires b).1 ∧
  q.a = advance r p.a b ∧ q.t = advance r p.t d ∧
  (∀ z ∈ q.zero, ∃ w ∈ p.cap d,
    z + price r p.t d ≤ w + pay r p.a b + price r q.t 0) ∧
  (∀ z ∈ q.pos, ∃ w ∈ p.pos, z + pay r p.t d ≤ w + pay r p.a b)

instance (c : Nat) (r : Reader) (p : Node) (b : Nat) (q : Node) :
    Decidable (Edge c r p b q) := by unfold Edge; infer_instance

def Closed (c : Nat) (r : Reader) (tab : List Node) : Prop :=
  ∀ p ∈ tab, Bound r p 1 (stack c p.wires 1) ∧
    ∀ b ∈ [0,1], ∃ q ∈ tab, Edge c r p b q

instance (c : Nat) (r : Reader) (tab : List Node) : Decidable (Closed c r tab) := by
  unfold Closed; infer_instance

variable {c g : Nat} {r : Reader} {tab : List Node}

theorem Closed.bound (h : Closed c r tab) (hf : Flushes c) (x : Nat) (hx : 0 < x)
    (p : Node) (hp : p ∈ tab) : Bound r p x (stack c p.wires x) := by
  induction x using Nat.strongRecOn generalizing p with
  | ind x ih =>
    obtain ⟨base,edges⟩ := h p hp
    by_cases he : x = 1
    · subst x; exact base
    obtain ⟨q,hq,hw,ha,ht,hz,hn⟩ := edges (x%2) (by simp; omega)
    have sub := ih (x/2) (by omega) (by omega) q hq
    rw [hw] at sub
    obtain ⟨z,hmem,hcost⟩ := sub
    rw [ha] at hcost
    rw [stack_step hf, Bound, price_step r p.a x hx]
    generalize stack c (feed c p.wires (x%2)).1 (x/2) = y at *
    generalize hd : (feed c p.wires (x%2)).2 = d at *
    by_cases h0 : y = 0
    · subst y
      obtain ⟨w,hmem',hstep⟩ := hz z hmem
      rw [Nat.mul_zero, Nat.add_zero]
      exact ⟨w,hmem',by omega⟩
    · rw [Node.cap, if_neg h0] at hmem
      obtain ⟨w,hmem',hstep⟩ := hn z hmem
      have hb : d < 2 := hd ▸ feed_bit c p.wires (x%2) (Nat.mod_lt _ (by decide))
      rw [ht] at hcost
      rw [Node.cap, if_neg (by omega), price_step r p.t _ (by omega),
        show (d+2*y)%2 = d by omega, show (d+2*y)/2 = y by omega]
      exact ⟨w,hmem',by omega⟩

def Valid (c g : Nat) (r : Reader) (tab : List Node) : Prop :=
  Flushes c ∧ 0 < g ∧ (∀ k ∈ r.charges, 0 < k) ∧ Closed c r tab ∧
  ∀ p ∈ List.range (2^g),
    price r 0 (run c p g) ≤ price r 0 p ∧
    ∃ q ∈ tab, q.wires = start c p g ∧ q.a = (takePrice r g 0 p).1 ∧ q.t = 0 ∧
      ∀ w ∈ q.zero ++ q.pos, w ≤ ((takePrice r g 0 p).2 : Int)

instance (c g : Nat) (r : Reader) (tab : List Node) :
    Decidable (Valid c g r tab) := by unfold Valid; infer_instance

theorem Valid.nonincrease (h : Valid c g r tab) (x : Nat) :
    price r 0 (run c x g) ≤ price r 0 x := by
  obtain ⟨hf,_,_,cl,roots⟩ := h
  by_cases hs : x < 2^g
  · exact (roots x (List.mem_range.mpr hs)).1
  let p := x % 2^g
  let u := x / 2^g
  have hp : p < 2^g := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hu : 0 < u := Nat.div_pos (Nat.le_of_not_gt hs) (Nat.two_pow_pos _)
  obtain ⟨q,hq,hw,ha,ht,init⟩ := (roots p (List.mem_range.mpr hp)).2
  obtain ⟨w,hm,hb⟩ := cl.bound hf u hu q hq
  have hw' : w ∈ q.zero ++ q.pos := by
    rw [List.mem_append]
    unfold Node.cap at hm
    split at hm
    · exact Or.inl hm
    · exact Or.inr hm
  have := init w hw'
  rw [hw,ha,ht] at hb
  have repr : x = p + 2^g*u := (Nat.mod_add_div ..).symm
  rw [repr, start_eq hf, Nat.div_eq_of_lt hp, Nat.zero_add, take_eq r _ _ _ _ hp hu]
  omega

def width (x : Nat) : Nat :=
  if x = 0 then 0 else width (x/2) + 1
termination_by x
decreasing_by omega

theorem width_le (hr : ∀ k ∈ r.charges, 0 < k) (a x : Nat) : width x ≤ price r a x := by
  induction x using Nat.strongRecOn generalizing a with
  | ind x ih =>
    by_cases h : x = 0
    · rw [width, if_pos h]; exact Nat.zero_le _
    have hp : 0 < pay r a (x%2) := by
      unfold pay List.getD
      by_cases hlt : 2*a+x%2 < r.charges.length
      · rw [List.getElem?_eq_getElem hlt]
        exact hr _ (List.getElem_mem ..)
      · rw [List.getElem?_eq_none (Nat.le_of_not_gt hlt)]
        decide
    have := ih (x/2) (by omega) (advance r a (x%2))
    rw [width, if_neg h, price_step r _ _ (by omega)]
    omega

theorem Valid.width_bound (h : Valid c g r tab) (x t : Nat) :
    width (run c x t) ≤ price r 0 (run c x (t%g)) := by
  have decay (m k : Nat) : price r 0 (run c x (m+g*k)) ≤ price r 0 (run c x m) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, run_add]
      exact Nat.le_trans (h.nonincrease _) ih
  have := decay (t%g) (t/g)
  rw [Nat.mod_add_div] at this
  exact Nat.le_trans (width_le h.2.2.1 0 _) this

theorem fits (x : Nat) : x < 2^width x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x = 0
    · subst x; exact Nat.two_pow_pos _
    have := ih (x/2) (by omega)
    rw [width, if_neg hx, Nat.pow_succ]
    omega

theorem Valid.cycles (h : Valid c g r tab) : Cycles c := by
  refine ⟨h.1, fun x => repeat_of_bounded ?_⟩
  obtain ⟨b,hb⟩ := finite_max (fun i => price r 0 (run c x i)) g
  refine ⟨2^b,fun t => ?_⟩
  have hw := Nat.le_trans (h.width_bound x t) (hb _ (Nat.mod_lt _ h.2.1))
  exact Nat.le_trans (Nat.le_of_lt (fits _)) (Nat.pow_le_pow_right (by decide) hw)

end OELPrice
