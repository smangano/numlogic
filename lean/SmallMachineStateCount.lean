import Std

/-!
# Why three states matter: an `n`-state scan widens by at most `n-2` wires

A scanning machine reads the wires of a finite input from the low wire up,
emits one bit per wire, and drops the bit emitted at wire 0. Finite inputs
are natural numbers, least significant wire first.

Assume only that every state falls silent on a run of false wires, which is
what "finite inputs go to finite inputs" means. Then

* `silent`: a state that still emits a one after `n-1` false wires would
  emit ones for ever, so everything emitted from the `n`-th false wire on
  is false;
* `widen`: an input below `2^w` has its tick below `2^(w+(n-2))`;
* `two_states_narrow`, `two_states_cycle`: with two states no tick widens
  any input, so every orbit repeats. This covers every two-state table at
  once, with no enumeration;
* `chain_tick`: for every `n ≥ 2` an `n`-state machine sends the input 1 to
  `2^(n-2)`, so the bound is attained, and three states are the fewest
  that widen an input.

`scan_testBit` and `tick_testBit` show that the numerical definition is the
wire-by-wire scan.
-/

namespace SmallMachineStateCount

structure Machine (n : Nat) where
  next : Fin n → Bool → Fin n
  out : Fin n → Bool → Bool

variable {n : Nat}

/-- The state reached from `q` after `k` false wires. -/
def idle (M : Machine n) (q : Fin n) : Nat → Fin n
  | 0 => q
  | k+1 => idle M (M.next q false) k

/-- Every state eventually emits only false on false wires. -/
def Finitary (M : Machine n) : Prop :=
  ∀ q, ∃ k, ∀ j, k ≤ j → M.out (idle M q j) false = false

/-- The first `B` bits emitted from `q` on false wires. -/
def flushTo (M : Machine n) (q : Fin n) : Nat → Nat
  | 0 => 0
  | B+1 => (M.out q false).toNat + 2 * flushTo M (M.next q false) B

/-- By `flushTo_stable`, `n-1` bits are all the bits there are. -/
def flush (M : Machine n) (q : Fin n) : Nat := flushTo M q (n-1)

def scan (M : Machine n) (q : Fin n) (x : Nat) : Nat :=
  if x = 0 then flush M q
  else (M.out q (x.testBit 0)).toNat + 2 * scan M (M.next q (x.testBit 0)) (x/2)
termination_by x
decreasing_by omega

/-- One tick from the starting state `s`: scan and drop the low wire. -/
def tick (M : Machine n) (s : Fin n) (x : Nat) : Nat := scan M s x / 2

def run (M : Machine n) (s : Fin n) (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => tick M s (run M s x t)

/-- The state before wire `i` of the input `x`. -/
def state (M : Machine n) (q : Fin n) (x : Nat) : Nat → Fin n
  | 0 => q
  | i+1 => M.next (state M q x i) (x.testBit i)

/-! ## Pigeonhole -/

-- Same elementary finite pigeonhole argument as SmallMachineDecision.
theorem collision (n : Nat) (f : Nat → Nat) (bound : ∀ i, f i < n) :
    ∃ a b : Nat, a < b ∧ b ≤ n ∧ f a = f b := by
  induction n generalizing f with
  | zero => have := bound 0; omega
  | succ n ih =>
    by_cases found : ∃ i, i < n+1 ∧ f i = f (n+1)
    · obtain ⟨i,hi,e⟩ := found
      exact ⟨i,n+1,hi,by omega,e⟩
    have avoid (i) (hi : i ≤ n) : f i ≠ f (n+1) :=
      fun e => found ⟨i,by omega,e⟩
    let g := fun i => if f i < f (n+1) then f i else f i - 1
    have bd (i) : g (min i n) < n := by
      have := avoid (min i n) (by omega)
      have := bound (min i n)
      have := bound (n+1)
      unfold g
      split <;> omega
    obtain ⟨a,b,lt,le,e⟩ := ih _ bd
    refine ⟨a,b,lt,by omega,?_⟩
    rw [Nat.min_eq_left (by omega),Nat.min_eq_left le] at e
    have := avoid a (by omega)
    have := avoid b le
    unfold g at e
    split at e <;> split at e <;> omega

/-! ## Silence after `n-1` false wires -/

theorem idle_add (M : Machine n) (q : Fin n) (a k : Nat) :
    idle M q (a+k) = idle M (idle M q a) k := by
  induction a generalizing q with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [show a+1+k = (a+k)+1 by omega]
    exact ih (M.next q false)

theorem idle_succ (M : Machine n) (q : Fin n) (k : Nat) :
    idle M q (k+1) = M.next (idle M q k) false := by
  rw [idle_add]; rfl

/-- The pigeonhole step. If a one is emitted at false wire `j ≥ n-1`, the
states up to there contain a repeat, and the one comes back for ever. -/
theorem silent {M : Machine n} (h : Finitary M) (q : Fin n) (j : Nat)
    (hj : n-1 ≤ j) : M.out (idle M q j) false = false := by
  obtain ⟨a,b,lt,le,e⟩ := collision n (fun i => (idle M q i).val) (fun i => (idle M q i).isLt)
  have eq : idle M q a = idle M q b := Fin.ext e
  have shift (i : Nat) (hi : a ≤ i) : idle M q (i+(b-a)) = idle M q i := by
    rw [show i+(b-a) = b+(i-a) by omega, idle_add, ← eq, ← idle_add]
    rw [show a+(i-a) = i by omega]
  have loop (m : Nat) : idle M q (j+m*(b-a)) = idle M q j := by
    induction m with
    | zero => rw [Nat.zero_mul]; rfl
    | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, shift _ (by omega), ih]
  obtain ⟨k,hk⟩ := h q
  have := hk (j+k*(b-a)) (by
    have : k * 1 ≤ k*(b-a) := Nat.mul_le_mul_left k (by omega)
    omega)
  rw [loop] at this
  exact this

theorem flushTo_lt (M : Machine n) (q : Fin n) (B : Nat) : flushTo M q B < 2^B := by
  induction B generalizing q with
  | zero => exact Nat.one_pos
  | succ B ih =>
    have := ih (M.next q false)
    have : (M.out q false).toNat < 2 := Bool.toNat_lt _
    rw [flushTo, Nat.pow_succ]
    omega

/-- Bits emitted after the machine has fallen silent add nothing. -/
theorem flushTo_stable (M : Machine n) (q : Fin n) (B C : Nat)
    (quiet : ∀ j, B ≤ j → M.out (idle M q j) false = false) :
    flushTo M q (B+C) = flushTo M q B := by
  induction B generalizing q with
  | zero =>
    rw [Nat.zero_add]
    induction C generalizing q with
    | zero => rfl
    | succ C ih =>
      have h0 : M.out q false = false := quiet 0 (Nat.le_refl _)
      have := ih (M.next q false) (fun j hj => quiet (j+1) (Nat.zero_le _))
      show (M.out q false).toNat + 2 * flushTo M (M.next q false) C = 0
      rw [h0, this]
      rfl
  | succ B ih =>
    rw [show B+1+C = (B+C)+1 by omega, flushTo, flushTo]
    rw [ih (M.next q false) (fun j hj => quiet (j+1) (by omega))]

/-- The zero-input recurrence: `flush` is the whole infinite scan of zeros. -/
theorem flush_step {M : Machine n} (h : Finitary M) (q : Fin n) :
    flush M q = (M.out q false).toNat + 2 * flush M (M.next q false) := by
  unfold flush
  rw [← flushTo_stable M q (n-1) 1 (fun j hj => silent h q j hj), flushTo]

theorem scan_zero (M : Machine n) (q : Fin n) : scan M q 0 = flush M q := by
  rw [scan, if_pos rfl]

theorem scan_step {M : Machine n} (h : Finitary M) (q : Fin n) (x : Nat) :
    scan M q x =
      (M.out q (x.testBit 0)).toNat + 2 * scan M (M.next q (x.testBit 0)) (x/2) := by
  by_cases hx : x = 0
  · subst x
    rw [scan_zero, Nat.zero_div, scan_zero]
    exact flush_step h q
  · rw [scan, if_neg hx]

/-! ## The scan read wire by wire -/

theorem state_succ (M : Machine n) (q : Fin n) (x i : Nat) :
    state M q x (i+1) = state M (M.next q (x.testBit 0)) (x/2) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [state, ih, state, Nat.testBit_add_one]

theorem scan_testBit {M : Machine n} (h : Finitary M) (q : Fin n) (x i : Nat) :
    (scan M q x).testBit i = M.out (state M q x i) (x.testBit i) := by
  induction i generalizing q x with
  | zero =>
    rw [scan_step h, state, Nat.testBit_zero]
    cases M.out q (x.testBit 0) <;> simp <;> omega
  | succ i ih =>
    rw [Nat.testBit_add_one, scan_step h, state_succ, Nat.testBit_add_one, ← ih]
    congr 1
    have : (M.out q (x.testBit 0)).toNat < 2 := Bool.toNat_lt _
    omega

/-- Output wire `i` of a tick is the bit emitted at input wire `i+1`. -/
theorem tick_testBit {M : Machine n} (h : Finitary M) (s : Fin n) (x i : Nat) :
    (tick M s x).testBit i = M.out (state M s x (i+1)) (x.testBit (i+1)) := by
  rw [← scan_testBit h, Nat.testBit_add_one]
  rfl

/-! ## The width bound -/

theorem scan_lt {M : Machine n} (h : Finitary M) (q : Fin n) (x w : Nat)
    (hx : x < 2^w) : scan M q x < 2^(w+(n-1)) := by
  induction w generalizing q x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst x
    rw [scan_zero, Nat.zero_add]
    exact flushTo_lt M q (n-1)
  | succ w ih =>
    have := ih (M.next q (x.testBit 0)) (x/2) (by rw [Nat.pow_succ] at hx; omega)
    have : (M.out q (x.testBit 0)).toNat < 2 := Bool.toNat_lt _
    rw [scan_step h, show w+1+(n-1) = (w+(n-1))+1 by omega, Nat.pow_succ]
    omega

/-- **An `n`-state machine widens an input by at most `n-2` wires per tick.** -/
theorem widen {M : Machine n} (h : Finitary M) (hn : 2 ≤ n) (s : Fin n) (x w : Nat)
    (hx : x < 2^w) : tick M s x < 2^(w+(n-2)) := by
  have := scan_lt h s x w hx
  rw [show w+(n-1) = (w+(n-2))+1 by omega, Nat.pow_succ] at this
  unfold tick
  omega

/-! ## Two states -/

/-- A two-state machine never widens an input. -/
theorem two_states_narrow {M : Machine 2} (h : Finitary M) (s : Fin 2) (x w : Nat)
    (hx : x < 2^w) : tick M s x < 2^w :=
  widen h (Nat.le_refl 2) s x w hx

theorem two_states_run {M : Machine 2} (h : Finitary M) (s : Fin 2) (x w : Nat)
    (hx : x < 2^w) (t : Nat) : run M s x t < 2^w := by
  induction t with
  | zero => exact hx
  | succ t ih => exact two_states_narrow h s _ w ih

/-- **Every two-state machine that preserves finite inputs cycles on every
input**, from every starting state. -/
theorem two_states_cycle {M : Machine 2} (h : Finitary M) (s : Fin 2) (x : Nat) :
    ∃ i j, i < j ∧ run M s x i = run M s x j := by
  obtain ⟨a,b,lt,_,e⟩ := collision (2^x) (fun t => run M s x t)
    (fun t => two_states_run h s x x Nat.lt_two_pow_self t)
  exact ⟨a,b,lt,e⟩

/-! ## The bound is attained: a chain of `n` states -/

/-- A true wire resets to state 0. False wires walk up to the last state
and stay there. Only state `n-2` emits a one, on a false wire. -/
def chain (n : Nat) (hn : 2 ≤ n) : Machine n where
  next q b := if b then ⟨0, by omega⟩ else ⟨min (q.val+1) (n-1), by omega⟩
  out q b := !b && (q.val+2 == n)

theorem chain_idle (hn : 2 ≤ n) (q : Fin n) (j : Nat) :
    (idle (chain n hn) q j).val = min (q.val+j) (n-1) := by
  induction j generalizing q with
  | zero => have := q.isLt; simp [idle]; omega
  | succ j ih =>
    rw [idle, ih]
    simp [chain]
    omega

theorem chain_finitary (hn : 2 ≤ n) : Finitary (chain n hn) := by
  intro q
  refine ⟨n, fun j hj => ?_⟩
  have e := chain_idle hn q j
  show (!false && ((idle (chain n hn) q j).val+2 == n)) = false
  rw [e]
  have : ¬ (min (q.val+j) (n-1) + 2 = n) := by omega
  simp [this]

theorem chain_flushTo (hn : 2 ≤ n) (d : Nat) (q : Fin n) (hq : q.val+2+d = n) :
    flushTo (chain n hn) q (d+1) = 2^d := by
  induction d generalizing q with
  | zero =>
    have : (chain n hn).out q false = true := by simp [chain]; omega
    rw [flushTo, this]
    rfl
  | succ d ih =>
    have o : (chain n hn).out q false = false := by simp [chain]; omega
    have := ih ((chain n hn).next q false) (by simp [chain]; omega)
    rw [flushTo, o, this, Nat.pow_succ]
    simp
    omega

/-- **Sharpness.** The input 1 has one wire and its tick `2^(n-2)` has
`n-1` wires, so the tick adds exactly `n-2` wires. -/
theorem chain_tick (hn : 2 ≤ n) : tick (chain n hn) ⟨0, by omega⟩ 1 = 2^(n-2) := by
  have f : flush (chain n hn) ⟨0, by omega⟩ = 2^(n-2) := by
    unfold flush
    rw [show n-1 = (n-2)+1 by omega]
    exact chain_flushTo hn (n-2) ⟨0, by omega⟩ (by simp; omega)
  have o : (chain n hn).out ⟨0, by omega⟩ true = false := by simp [chain]
  have nx : (chain n hn).next ⟨0, by omega⟩ true = ⟨0, by omega⟩ := by simp [chain]
  unfold tick
  rw [scan_step (chain_finitary hn), show Nat.testBit 1 0 = true by decide, o, nx,
    show 1/2 = 0 by decide, scan_zero, f]
  simp

/-- Three states are the fewest that widen: this three-state machine
doubles the input 1, and by `two_states_narrow` no two-state machine
widens anything. -/
theorem three_states_widen :
    Finitary (chain 3 (by decide)) ∧ tick (chain 3 (by decide)) 0 1 = 2 :=
  ⟨chain_finitary _, chain_tick (by decide)⟩

end SmallMachineStateCount
