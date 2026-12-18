import SmallMachinePump

/-!
# Strict growth after several scans

To compare tick j with tick j+k, first consume j+k low input bits.
The unread input x goes through two stacks A and B of j and k scans.
The earlier value has the form p + 2^k A(x) and the later one is B(A(x)).
A table supplies a lower bound on B(A(x)) - 2^k A(x) for every x > 0.
We check the bound at x = 1 and its propagation through both bit choices.
Only the initial rows need to cover the discarded prefix p strictly.
-/

namespace SmallMachineGrowth

open SmallMachineSlow SmallMachinePump

def stack (c : Nat) : List State → Nat → Nat
  | [], x => x
  | q :: qs, x => stack c qs (scan c q x)

def feed (c : Nat) : List State → Nat → List State × Nat
  | [], b => ([], b)
  | q :: qs, b =>
    let r := feed c qs (out c q (low b))
    (next c q (low b) :: r.1, r.2)

theorem stack_append (c : Nat) (qs rs : List State) (x : Nat) :
    stack c (qs ++ rs) x = stack c rs (stack c qs x) := by
  induction qs generalizing x with
  | nil => rfl
  | cons q qs ih => exact ih (scan c q x)

theorem feed_bit (c : Nat) (qs : List State) (b : Nat) (hb : b < 2) :
    (feed c qs b).2 < 2 := by
  induction qs generalizing b with
  | nil => exact hb
  | cons q qs ih => exact ih _ (Nat.mod_lt _ (by decide))

theorem stack_step {c : Nat} (hf : Flushes c) (qs : List State) (x : Nat) :
    stack c qs x = (feed c qs (x%2)).2 + 2 * stack c (feed c qs (x%2)).1 (x/2) := by
  induction qs generalizing x with
  | nil => exact (Nat.mod_add_div x 2).symm
  | cons q qs ih =>
    have ho : out c q (low x) < 2 := Nat.mod_lt _ (by decide)
    have hl : low (x%2) = low x := Fin.ext (Nat.mod_mod x 2)
    rw [stack, ih, scan_step hf]
    rw [show (out c q (low x) + 2 * scan c (next c q (low x)) (x/2)) % 2 =
      out c q (low x) by omega, show
      (out c q (low x) + 2 * scan c (next c q (low x)) (x/2)) / 2 =
      scan c (next c q (low x)) (x/2) by omega, feed, hl]
    rfl

theorem stack_push {c : Nat} (hf : Flushes c) (qs : List State) (p x : Nat) :
    stack c qs (p + 2*x) =
      (feed c qs (p%2)).2 + 2 * stack c (feed c qs (p%2)).1 (p/2+x) := by
  rw [stack_step hf, show (p + 2*x)%2 = p%2 by omega,
    show (p + 2*x)/2 = p/2+x by omega]

/-- State of the stack after the triangular part in which each new
layer discards its first output bit. -/
def start (c p : Nat) : Nat → List State
  | 0 => []
  | t+1 =>
    let r := feed c (start c p t) (p / 2^t % 2)
    r.1 ++ [next c 0 (low r.2)]

theorem start_eq {c : Nat} (hf : Flushes c) (p x t : Nat) :
    run c (p + 2^t*x) t = stack c (start c p t) (p / 2^t + x) := by
  induction t generalizing x with
  | zero => simp [run, start, stack]
  | succ t ih =>
    let r := feed c (start c p t) (p / 2^t % 2)
    have hb : r.2 < 2 := feed_bit _ _ _ (Nat.mod_lt _ (by decide))
    rw [run, Nat.pow_succ, Nat.mul_assoc, ih, stack_push hf, tick_step hf, start,
      stack_append, ← Nat.div_div_eq_div_mul]
    change scan _ (next _ _ (low (r.2 + 2 * _))) ((r.2 + 2 * _) / 2) =
      scan _ (next _ _ (low r.2)) _
    generalize stack c r.1 (p / 2^t / 2 + x) = a
    have hl : low (r.2 + 2 * a) = low r.2 := Fin.ext (by simp only [low]; omega)
    rw [hl, show (r.2 + 2*a)/2 = a by omega]

/-- Read k more bits through an already active stack. -/
def split (c : Nat) : Nat → List State → Nat → List State × Nat
  | 0, qs, _ => (qs, 0)
  | k+1, qs, p =>
    let r := feed c qs (p%2)
    let s := split c k r.1 (p/2)
    (s.1, r.2 + 2*s.2)

theorem split_eq {c : Nat} (hf : Flushes c) (k : Nat) (qs : List State) (p x : Nat)
    (hp : p < 2^k) :
    (split c k qs p).2 < 2^k ∧
    stack c qs (p + 2^k*x) =
      (split c k qs p).2 + 2^k * stack c (split c k qs p).1 x := by
  induction k generalizing qs p with
  | zero =>
    have : p = 0 := by simpa using hp
    simp [this, split]
  | succ k ih =>
    rw [Nat.pow_succ] at hp
    have hb := feed_bit c qs (p%2) (Nat.mod_lt _ (by decide))
    obtain ⟨h,e⟩ := ih (feed c qs (p%2)).1 (p/2) (by omega)
    simp only [split, Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc]
    rw [stack_push hf, e]
    omega

structure Entry where
  a : List State
  b : List State
  w : Nat

/-- The edge inequality makes the lower bound inductive on the
unread input. The factor two is the weight of the next wire. -/
def Edge (c k : Nat) (r : Entry) (d : Nat) (s : Entry) : Prop :=
  s.a = (feed c r.a d).1 ∧
  s.b = (feed c r.b (feed c r.a d).2).1 ∧
  2^k * (feed c r.a d).2 + r.w ≤ (feed c r.b (feed c r.a d).2).2 + 2*s.w

instance (c k : Nat) (r : Entry) (d : Nat) (s : Entry) :
    Decidable (Edge c k r d s) := by unfold Edge; infer_instance

def Closed (c k : Nat) (tab : List Entry) : Prop :=
  ∀ r ∈ tab,
    2^k * stack c r.a 1 + r.w ≤ stack c r.b (stack c r.a 1) ∧
    (∃ s ∈ tab, Edge c k r 0 s) ∧
    (∃ s ∈ tab, Edge c k r 1 s)

instance (c k : Nat) (tab : List Entry) : Decidable (Closed c k tab) := by
  unfold Closed
  infer_instance

theorem Closed.bound {c k : Nat} {tab : List Entry} (h : Closed c k tab)
    (hf : Flushes c) (x : Nat) (hx : 0 < x) (r : Entry) (hr : r ∈ tab) :
    2^k * stack c r.a x + r.w ≤ stack c r.b (stack c r.a x) := by
  induction x using Nat.strongRecOn generalizing r with
  | ind x ih =>
    obtain ⟨base,zero,one⟩ := h r hr
    by_cases he : x = 1
    · subst x; exact base
    have edge : ∃ s ∈ tab, Edge c k r (x%2) s := by
      rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with e | e
      · rw [e]; exact zero
      · rw [e]; exact one
    obtain ⟨s,hs,ha,hb,hw⟩ := edge
    have hi := ih (x/2) (by omega) (by omega) s hs
    rw [ha,hb] at hi
    have bit := feed_bit c r.a (x%2) (Nat.mod_lt _ (by decide))
    rw [stack_step hf r.a, stack_push hf r.b, Nat.mod_eq_of_lt bit,
      Nat.div_eq_of_lt bit, Nat.zero_add, Nat.mul_add, Nat.mul_left_comm (2^k) 2]
    omega

def Covers (c j k : Nat) (tab : List Entry) : Prop :=
  ∀ p ∈ List.range (2^j), ∀ d ∈ List.range (2^k), ∃ r ∈ tab,
    r.a = (split c k (start c p j) d).1 ∧
    r.b = start c (split c k (start c p j) d).2 k ∧
    (split c k (start c p j) d).2 < r.w

instance (c j k : Nat) (tab : List Entry) : Decidable (Covers c j k tab) := by
  unfold Covers
  infer_instance

/-- The comparison holds for every input with at least one bit beyond
the first j+k wires, with no test on the remaining wires. -/
theorem strict {c j k : Nat} {tab : List Entry} (hf : Flushes c)
    (closed : Closed c k tab) (covers : Covers c j k tab)
    (x : Nat) (hx : 2^(j+k) ≤ x) : run c x j < run c x (j+k) := by
  let p := x % 2^j
  let d := x / 2^j % 2^k
  let u := x / 2^j / 2^k
  have hp : p < 2^j := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hd : d < 2^k := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hu : 0 < u := by
    unfold u
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    exact Nat.div_pos hx (Nat.two_pow_pos _)
  have repr : x = p + 2^j * (d + 2^k*u) := by
    unfold p d u
    rw [Nat.mod_add_div, Nat.mod_add_div]
  obtain ⟨r,hr,ha,hb,hw⟩ := covers p (List.mem_range.mpr hp) d (List.mem_range.mpr hd)
  have h := closed.bound hf u hu r hr
  rw [ha,hb] at h
  obtain ⟨small,part⟩ := split_eq hf k (start c p j) d u hd
  rw [run_add, repr, start_eq hf, Nat.div_eq_of_lt hp, Nat.zero_add, part,
    start_eq hf, Nat.div_eq_of_lt small, Nat.zero_add]
  omega

structure Certificate where
  c : Nat
  j : Nat
  k : Nat
  seed : Nat
  tab : List Entry

def Valid (d : Certificate) : Prop :=
  Flushes d.c ∧ 0 < d.k ∧ Closed d.c d.k d.tab ∧ Covers d.c d.j d.k d.tab ∧
  ∀ i ∈ List.range (d.j+d.k), 2^(d.j+d.k) ≤ run d.c d.seed i

instance (d : Certificate) : Decidable (Valid d) := by
  unfold Valid
  infer_instance

/-- The initial j+k samples clear the threshold. Thereafter the
comparison keeps every sample above it and makes each k-th sample grow. -/
theorem Valid.escape {d : Certificate} (hd : Valid d) :
    Flushes d.c ∧ Escapes d.c d.seed := by
  obtain ⟨hf,hk,hcl,hco,seed⟩ := hd
  have step (t : Nat) (ht : 2^(d.j+d.k) ≤ run d.c d.seed t) :
      run d.c d.seed (t+d.j) < run d.c d.seed (t+d.j+d.k) := by
    rw [Nat.add_assoc, run_add, run_add d.c d.seed t (d.j+d.k)]
    exact strict hf hcl hco _ ht
  have high (t : Nat) : 2^(d.j+d.k) ≤ run d.c d.seed t := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases h : t < d.j+d.k
      · exact seed _ (List.mem_range.mpr h)
      obtain ⟨a,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
      have lt := step a (ih a (by omega))
      rw [show t = a+d.j+d.k by omega]
      exact Nat.le_trans (ih (a+d.j) (by omega)) (Nat.le_of_lt lt)
  refine ⟨hf, unbounded_escapes ?_⟩
  intro b
  have grows (n : Nat) : n ≤ run d.c d.seed (n*d.k+d.j) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have h := step (n*d.k) (high _)
      rw [Nat.succ_mul, Nat.add_right_comm]
      exact Nat.lt_of_le_of_lt ih h
  exact ⟨(b+1)*d.k+d.j, grows (b+1)⟩

end SmallMachineGrowth
