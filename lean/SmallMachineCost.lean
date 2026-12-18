import SmallMachineBound
import SmallMachineGrowth

/-!
# Weighted word costs for cycling certificates

Read the finite word from its least significant bit, charging a positive
cost at each bit. The cost may depend on a short history. A final charge
depends on the last history. Compare costs after j and j+k ticks by
propagating a credit through two stacks of scans.
-/

namespace SmallMachineCost
open SmallMachineSlow SmallMachineBound SmallMachineGrowth SmallMachinePump

structure Rule where
  size : Nat
  root : Nat
  weights : List Nat
  first : List Nat
  last : List Nat

def advance (r : Rule) (s b : Nat) :=
  let v := 2*s+b
  if v < r.size then v else r.size + v % r.size

def pay (r : Rule) (s b : Nat) :=
  let v := 2*s+b
  let i := v % r.size
  max 1 (r.weights[i]?.getD 0) +
    if r.size ≤ v ∧ v < 2*r.size then r.first[i]?.getD 0 else 0

def finish (r : Rule) (s : Nat) := r.last[s % r.size]?.getD 0

def cost (r : Rule) (s x : Nat) : Nat :=
  if x = 0 then finish r s
  else pay r s (x%2) + cost r (advance r s (x%2)) (x/2)
termination_by x
decreasing_by omega

theorem cost_step (r : Rule) (s x : Nat) (h : 0 < x) :
    cost r s x = pay r s (x%2) + cost r (advance r s (x%2)) (x/2) := by
  rw [cost,if_neg (Nat.ne_of_gt h)]

theorem cost_bound (r : Rule) (s x : Nat) : x < 2 ^ cost r s x := by
  induction x using Nat.strongRecOn generalizing s with
  | ind x ih =>
    by_cases h : x = 0
    · subst x; exact Nat.two_pow_pos _
    have hp : 1 ≤ pay r s (x%2) := by unfold pay; dsimp; omega
    have hi := ih (x/2) (by omega) (advance r s (x%2))
    rw [cost_step r _ _ (by omega)]
    rw [Nat.pow_add]
    have := Nat.mul_le_mul_right (2 ^ cost r (advance r s (x%2)) (x/2))
      (Nat.pow_le_pow_right (by decide : 0 < 2) hp)
    omega

theorem padded (r : Rule) (s b x : Nat) (hb : b < 2)
    (pad : finish r s ≤ pay r s 0 + finish r (advance r s 0)) :
    cost r s (b + 2*x) ≤ pay r s b + cost r (advance r s b) x := by
  by_cases hx : b+2*x = 0
  · have : b = 0 := by omega
    subst b
    have : x = 0 := by omega
    subst x
    rw [Nat.mul_zero, Nat.add_zero, cost, if_pos rfl, cost, if_pos rfl]
    exact pad
  rw [cost_step r _ _ (by omega), show (b+2*x)%2 = b by omega,
    show (b+2*x)/2 = x by omega]
  exact Nat.le_refl _

/-- States in this set can never produce an all-zero suffix. -/
def Nonzero (c : Nat) (bad : List (List State)) : Prop :=
  ∀ q ∈ bad, 0 < stack c q 0 ∧
    ∀ d ∈ [0,1], (feed c q d).2 = 0 → (feed c q d).1 ∈ bad

instance (c : Nat) (bad : List (List State)) : Decidable (Nonzero c bad) := by
  unfold Nonzero; infer_instance

theorem Nonzero.sound {c : Nat} {bad : List (List State)} (h : Nonzero c bad)
    (hf : Flushes c) (q : List State) (hq : q ∈ bad) (u : Nat) : 0 < stack c q u := by
  induction u using Nat.strongRecOn generalizing q with
  | ind u ih =>
    by_cases hu : u = 0
    · subst u; exact (h q hq).1
    rw [stack_step hf]
    by_cases hz : (feed c q (u%2)).2 = 0
    · have := ih (u/2) (by omega) _ ((h q hq).2 (u%2) (by simp; omega) hz)
      omega
    omega

structure Node where
  a : List State
  b : List State
  x : Nat
  z : Nat
  skip : Nat
  credit : Nat

def Edge (c : Nat) (r : Rule) (p : Node) (d : Nat) (q : Node) : Prop :=
  let y := feed c p.a d
  let z := feed c p.b y.2
  q.a = y.1 ∧ q.b = z.1 ∧
  q.x = advance r p.x y.2 ∧ q.z = advance r p.z z.2 ∧
  q.skip = p.skip - 1 ∧
  q.credit + pay r p.z z.2 ≤ p.credit + pay r p.x y.2

instance (c : Nat) (r : Rule) (p : Node) (d : Nat) (q : Node) :
    Decidable (Edge c r p d q) := by unfold Edge; infer_instance

def Closed (c : Nat) (r : Rule) (bad : List (List State)) (tab : List Node) : Prop :=
  ∀ p ∈ tab,
    finish r p.z ≤ pay r p.z 0 + finish r (advance r p.z 0) ∧
    ∀ d ∈ [0,1],
      (∃ q ∈ tab, Edge c r p d q) ∧
      (p.skip = 0 → (feed c p.a d).2 = 1 → (feed c p.a d).1 ∉ bad →
        cost r p.z (stack c p.b 1) ≤ cost r p.x 1 + p.credit)

instance (c : Nat) (r : Rule) (bad : List (List State)) (tab : List Node) :
    Decidable (Closed c r bad tab) := by unfold Closed; infer_instance

theorem Closed.bound {c : Nat} {r : Rule} {bad : List (List State)} {tab : List Node}
    (h : Closed c r bad tab) (hf : Flushes c) (hn : Nonzero c bad)
    (x u : Nat) (p : Node) (hp : p ∈ tab) (eq : x = stack c p.a u)
    (hx : 2^p.skip ≤ x) :
    cost r p.z (stack c p.b x) ≤ cost r p.x x + p.credit := by
  induction x using Nat.strongRecOn generalizing p u with
  | ind x ih =>
    obtain ⟨pad,edges⟩ := h p hp
    obtain ⟨⟨q,hq,ha,hb,h1,h2,hs,hw⟩,base⟩ :=
      edges (u%2) (by simp; omega)
    rw [stack_step hf] at eq
    have hy := feed_bit c p.a (u%2) (Nat.mod_lt _ (by decide))
    have e : (feed c p.a (u%2)).2 = x%2 := by omega
    have e' : x/2 = stack c (feed c p.a (u%2)).1 (u/2) := by omega
    have pos := Nat.two_pow_pos p.skip
    by_cases hx1 : x = 1
    · rw [hx1]
      have skip : p.skip = 0 := by
        by_cases hpos : p.skip = 0
        · exact hpos
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ p.skip by omega)
        omega
      apply base skip (by omega)
      intro mem
      have := hn.sound hf _ mem (u/2)
      omega
    rw [e] at hb h1 h2 hw
    have lower : 2^q.skip ≤ x/2 := by
      rw [hs]
      cases hskip : p.skip with
      | zero => simp; omega
      | succ n =>
        rw [hskip, Nat.pow_succ] at hx
        simp; omega
    have smaller := ih (x/2) (by omega) (u/2) q hq (by rw [ha,e']) lower
    rw [hb,h1,h2] at smaller
    rw [stack_step hf, cost_step r p.x x (by omega)]
    have bound := padded r p.z _ (stack c (feed c p.b (x%2)).1 (x/2))
      (feed_bit c p.b (x%2) (Nat.mod_lt _ (by decide))) pad
    omega

/-- Process a known low word without trimming zeros at its upper end. -/
def takeCost (r : Rule) : Nat → Nat → Nat → Nat × Nat
  | 0, s, _ => (s,0)
  | k+1, s, d =>
    let y := takeCost r k (advance r s (d%2)) (d/2)
    (y.1,pay r s (d%2) + y.2)

theorem take_eq (r : Rule) (k s d x : Nat) (hd : d < 2^k) (hx : 0 < x) :
    cost r s (d+2^k*x) =
      (takeCost r k s d).2 + cost r (takeCost r k s d).1 x := by
  induction k generalizing d s with
  | zero =>
    have : d = 0 := by simpa using hd
    simp [this,takeCost]
  | succ k ih =>
    rw [Nat.pow_succ] at hd
    rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc]
    have pos := Nat.mul_pos (Nat.two_pow_pos k) hx
    rw [cost_step r s _ (by omega), show (d+2*(2^k*x))%2 = d%2 by omega,
      show (d+2*(2^k*x))/2 = d/2+2^k*x by omega, ih _ _ (by omega), takeCost]
    simp [Nat.add_assoc]

structure Cert where
  c : Nat
  j : Nat
  k : Nat
  n : Nat
  r : Rule
  bad : List (List State)
  tab : List Node

def Valid (d : Cert) : Prop :=
  Flushes d.c ∧ 0 < d.k ∧ Nonzero d.c d.bad ∧ Closed d.c d.r d.bad d.tab ∧
  ∀ p ∈ List.range (2^d.j), ∀ v ∈ List.range (2^d.k),
    let a := split d.c d.k (start d.c p d.j) v
    let paid := takeCost d.r d.k d.r.root a.2
    ∃ q ∈ d.tab, q.a = a.1 ∧ q.b = start d.c a.2 d.k ∧
      q.x = paid.1 ∧ q.z = d.r.root ∧ q.skip = d.n ∧ q.credit ≤ paid.2

instance (d : Cert) : Decidable (Valid d) := by unfold Valid; infer_instance

theorem Valid.drop {d : Cert} (h : Valid d) (x : Nat)
    (hx : 2^(d.k+d.n) ≤ run d.c x d.j) :
    cost d.r d.r.root (run d.c (run d.c x d.j) d.k) ≤ cost d.r d.r.root (run d.c x d.j) := by
  obtain ⟨hf,_,hn,hcl,init⟩ := h
  let p := x % 2^d.j
  let v := x / 2^d.j % 2^d.k
  let u := x / 2^d.j / 2^d.k
  have hp : p < 2^d.j := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hv : v < 2^d.k := Nat.mod_lt _ (Nat.two_pow_pos _)
  have repr : x = p + 2^d.j * (v + 2^d.k*u) := by
    unfold p v u
    rw [Nat.mod_add_div, Nat.mod_add_div]
  obtain ⟨q,hq,ha,hb,h1,h2,hs,hw⟩ := init p (List.mem_range.mpr hp) v (List.mem_range.mpr hv)
  obtain ⟨small,part⟩ := split_eq hf d.k (start d.c p d.j) v u hv
  have e := start_eq hf p (v + 2^d.k*u) d.j
  rw [← repr, Nat.div_eq_of_lt hp, Nat.zero_add, part] at e
  rw [e] at hx ⊢
  rw [Nat.pow_add] at hx
  have lower : 2^d.n ≤ stack d.c (split d.c d.k (start d.c p d.j) v).1 u := by
    apply Nat.le_of_not_gt
    intro lt
    have mul := Nat.mul_le_mul_left (2^d.k) lt
    rw [Nat.mul_succ] at mul
    omega
  have bound := hcl.bound hf hn _ u q hq (by rw [ha]) (by rw [hs]; exact lower)
  rw [hb,h1,h2] at bound
  rw [start_eq hf, Nat.div_eq_of_lt small, Nat.zero_add,
    take_eq d.r _ _ _ _ small (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lower)]
  omega

theorem Valid.cycles {d : Cert} (h : Valid d) : Cycles d.c := by
  refine ⟨h.1, fun x => repeat_of_bounded ?_⟩
  let f := cost d.r d.r.root
  obtain ⟨a,ha⟩ := finite_max (fun i => f (run d.c x i)) (d.j+d.k)
  obtain ⟨b,hb⟩ := finite_max (fun y => f (run d.c y d.k)) (2^(d.k+d.n))
  have bounded (i : Nat) : f (run d.c x i) ≤ max a b := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases hi : i < d.j+d.k
      · exact Nat.le_trans (ha _ hi) (Nat.le_max_left ..)
      obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
      have prev := ih (m+d.j) (by have := h.2.1; omega)
      rw [show i = m+d.j+d.k by omega, run_add, run_add d.c x m]
      by_cases big : 2^(d.k+d.n) ≤ run d.c (run d.c x m) d.j
      · rw [run_add] at prev
        exact Nat.le_trans (h.drop (run d.c x m) big) prev
      exact Nat.le_trans (hb _ (Nat.lt_of_not_ge big)) (Nat.le_max_right ..)
  refine ⟨2^(max a b),fun i => ?_⟩
  exact Nat.le_trans (Nat.le_of_lt (cost_bound _ _ _))
    (Nat.pow_le_pow_right (by decide) (bounded i))

end SmallMachineCost
