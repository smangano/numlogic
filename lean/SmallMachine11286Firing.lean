import SmallMachine11286Gray
import SmallMachinePermutation

/-!
# A short recurrence law for the Gray factor of 11286

Call a value quiet if its orbit under R alone returns within two steps.
On the actual machine F, exactly nine seeds are quiet for six consecutive
observations beginning at time zero. Only 0 and 1 remain quiet for
thirteen observations. Input 14 witnesses sharpness.

The finite check below tracks six parsers at once. Each scanner starts
one wire later than the preceding one. After all six have started, no
reachable scanner stack can process a final one followed by zeros.
-/

namespace SmallMachine11286Firing
open SmallMachineSlow SmallMachine11286Gray SmallMachinePump

/-! ## A parser synchronized with the original scanner

The states signify fresh, after 1, after 11, after 110 and after 111.
The last two forbid a one on the next wire. -/

private abbrev Q := Fin 5
private def state (q : Q) : State :=
  if q = 3 then 1 else if q = 4 then 0 else ⟨q.val % 3, Nat.mod_lt _ (by decide)⟩

private def advance (q : Q) (b : Bit) : Q :=
  if q = 2 then (if b = 0 then 3 else 4)
  else if b = 0 then 0 else if q = 0 then 1 else 2

private def allows (q : Q) (b : Bit) : Bool := decide (q < 3 ∨ b = 0)
private def output (q : Q) (b : Bit) : Bit :=
  ⟨out 11286 (state q) b, Nat.mod_lt _ (by decide)⟩

private theorem advance_state (q : Q) (b : Bit) (h : allows q b = true) :
    state (advance q b) = next 11286 (state q) b :=
  (by decide : ∀ q b, allows q b = true → state (advance q b) = next 11286 (state q) b) q b h

private def safe (q : Q) (x : Nat) : Bool :=
  if x = 0 then true
  else allows q (low x) && safe (advance q (low x)) (x/2)
termination_by x
decreasing_by omega

private theorem safe_step (q : Q) (x : Nat) :
    safe q x = (allows q (low x) && safe (advance q (low x)) (x/2)) := by
  by_cases h : x = 0
  · subst x
    rw [safe, if_pos rfl, Nat.zero_div, safe, if_pos rfl]
    exact (by decide : ∀ q, true = (allows q (low 0) && true)) q
  · rw [safe, if_neg h]

private theorem go (q : Q) (b : Bit) (x : Nat) :
    safe q (b.val + 2*x) = (allows q b && safe (advance q b) x) := by
  rw [safe_step, show low (b.val + 2*x) = b from Fin.ext (by change (b.val + 2*x)%2 = b.val; omega),
    show (b.val + 2*x)/2 = x by omega]

private theorem go0 (q : Q) (x : Nat) : safe q (2*x) = safe (advance q 0) x := by
  simpa only [Fin.val_zero, Nat.zero_add, show allows q 0 = true from
    (by decide : ∀ a, allows a 0 = true) q, Bool.true_and] using go q 0 x

private theorem go1 (q : Q) (x : Nat) :
    safe q (1+2*x) = (allows q 1 && safe (advance q 1) x) := go q 1 x

private theorem parser (x : Nat) : safe 0 x = !fires x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [fires]
    split
    · subst x
      rw [safe, if_pos rfl]; rfl
    split
    · conv => lhs; arg 2; rw [show x = 2*(x/2) by omega]
      rw [go0, show advance 0 0 = 0 by decide, ih _ (by omega)]
    split
    · conv => lhs; arg 2; rw [show x = 1+2*(2*(x/4)) by omega]
      rw [go1, go0, show advance (advance 0 1) 0 = 0 by decide, ih _ (by omega)]
      rfl
    · have h : safe 0 x = (decide (x%16 < 8) && safe 0 (x/16)) := by
        rcases (show x % 16 = 3 ∨ x % 16 = 7 ∨ x % 16 = 11 ∨ x % 16 = 15 by omega)
          with h|h|h|h
        · rw [h]
          conv => lhs; arg 2; rw [show x = 1+2*(1+2*(2*(2*(x/16)))) by omega]
          rw [go1, go1, go0, go0]; rfl
        · rw [h]
          conv => lhs; arg 2; rw [show x = 1+2*(1+2*(1+2*(2*(x/16)))) by omega]
          rw [go1, go1, go1, go0]; rfl
        · rw [h]
          conv => lhs; arg 2; rw [show x = 1+2*(1+2*(2*(1+2*(x/16)))) by omega]
          rw [go1, go1, go0, go1]; rfl
        · rw [h]
          conv => lhs; arg 2; rw [show x = 1+2*(1+2*(1+2*(1+2*(x/16)))) by omega]
          rw [go1, go1, go1, go1]; rfl
      rw [h, ih _ (by omega)]
      by_cases h8 : x%16 < 8 <;> simp [h8]


/-! ## Count every event, continuing the actual scan after the first one -/

/-- A pending event means C read the preceding (less significant) bit.
The event counts exactly when the present bit is one. -/
def countFrom (q : State) (pending : Bool) (x : Nat) : Nat :=
  if x = 0 then 0
  else (if pending && low x == 1 then 1 else 0) +
    countFrom (next 11286 q (low x)) (decide (q = 2)) (x/2)
termination_by x
decreasing_by omega

def multiplicity (x : Nat) := countFrom 0 false x

private theorem count_safe (q : Q) (x : Nat) :
    countFrom (state q) (decide (q ≥ 3)) x = 0 ↔ safe q x = true := by
  induction x using Nat.strongRecOn generalizing q with
  | ind x ih =>
    rw [countFrom, safe]
    by_cases z : x = 0
    · simp [z]
    rw [if_neg z, if_neg z]
    conv => rhs; rw [Bool.and_eq_true_iff]
    have flags : ∀ (a : Q) (b : Bit),
        (decide (a ≥ 3) && b == 1) = !allows a b ∧
        decide (state a = 2) = decide (advance a b ≥ 3) := by decide
    simp only [(flags q (low x)).1, (flags q (low x)).2]
    cases e : allows q (low x) with
    | true =>
      rw [← advance_state _ _ e]
      simpa using ih (x/2) (by omega) (advance q (low x))
    | false => simp

theorem multiplicity_zero (x : Nat) : multiplicity x = 0 ↔ R (R x) = x := by
  rw [square_return_iff]
  have eq := count_safe 0 x
  rw [parser, Bool.not_eq_true'] at eq
  exact eq

theorem multiplicity_pos (x : Nat) : 0 < multiplicity x ↔ EscapesR x := by
  rw [Nat.pos_iff_ne_zero, ne_eq, multiplicity_zero, square_return_iff, escapes_iff]
  cases fires x <;> decide

/-- Test observations at times 0,...,n-1 and the first excess at n. -/
def firstExcess (k : Nat) : Nat → Nat → Bool
  | x, 0 => decide (k < multiplicity x)
  | x, n+1 => decide (multiplicity x ≤ k) && firstExcess k (tick 11286 x) n

theorem firstExcess_iff (k x n : Nat) :
    firstExcess k x n = true ↔
    (∀ t, t < n → multiplicity (run 11286 x t) ≤ k) ∧ k < multiplicity (run 11286 x n) := by
  induction n generalizing x with
  | zero => simp [firstExcess,run]
  | succ n ih =>
    have step (i : Nat) : run 11286 x (i+1) = run 11286 (tick 11286 x) i := by
      rw [Nat.add_comm,run_add]; rfl
    rw [firstExcess, Bool.and_eq_true_iff, decide_eq_true_eq, ih, step]
    constructor
    · rintro ⟨a,b,c⟩
      refine ⟨?_,c⟩
      rintro (_|t) lt
      · exact a
      · rw [step]; exact b t (by omega)
    · rintro ⟨b,c⟩
      refine ⟨b 0 (by omega),?_,c⟩
      intro t lt
      rw [← step]
      exact b _ (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem threshold_examples :
    firstExcess 0 14 12 ∧ firstExcess 1 64 30 ∧ firstExcess 2 472 127 ∧
    run 11286 472 29 = 11 ∧ run 11286 472 127 = 43794 ∧
    firstExcess 2 11 98 := by decide +kernel

/- The maximal low-multiplicity stretch through 11 at ceiling three
has length 150. The stretch through 128 is longer. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem longer_at_three :
    tick 11286 1887 = 1798 ∧ 3 < multiplicity 1887 ∧
    run 11286 1798 36 = 11 ∧ firstExcess 3 1798 150 ∧
    tick 11286 7510 = 7169 ∧ 3 < multiplicity 7510 ∧
    run 11286 7169 150 = 128 ∧ firstExcess 3 7169 174 := by decide +kernel

/-! ## Transfer one input wire through a stack -/

private def quiet : Nat → Nat → Bool
  | 0, _ => true
  | n+1, x => safe 0 x && quiet n (tick 11286 x)

private def test : List Q → Nat → Nat → Bool
  | [], n, x => quiet n x
  | q::qs, n, x => safe q x && test qs n (scan 11286 (state q) x)

private def legal : List Q → Bit → Bool
  | [], _ => true
  | q::qs, b => allows q b && legal qs (output q b)

private def move : List Q → Nat → Bit → List Q
  | [], 0, _ => []
  | [], _+1, b => [advance 0 b]
  | q::qs, n, b => advance q b :: move qs n (output q b)

private theorem flushF : Flushes 11286 := by decide

private theorem wire (qs : List Q) (n x : Nat) :
    test qs n x = (legal qs (low x) && test (move qs n (low x)) (n-1) (x/2)) := by
  induction qs generalizing x with
  | nil =>
    cases n with
    | zero => rfl
    | succ m =>
      have ok : allows 0 (low x) = true := (by decide : ∀ b, allows 0 b = true) _
      rw [test, quiet, safe_step, tick_step flushF, move, test, test, advance_state 0 _ ok,
          ok, legal, Bool.true_and, Bool.true_and]
      rfl
  | cons q qs ih =>
    rw [test, safe_step, ih, legal, move, test]
    by_cases allowed : allows q (low x) = true
    · have lo : low (scan 11286 (state q) x) = output q (low x) := by
        apply Fin.ext
        change scan 11286 (state q) x % 2 = out 11286 (state q) (low x)
        have : out 11286 (state q) (low x) < 2 := Nat.mod_lt _ (by decide)
        rw [scan_step flushF]; omega
      have hi : scan 11286 (state q) x / 2 =
          scan 11286 (state (advance q (low x))) (x/2) := by
        rw [advance_state q _ allowed, scan_step flushF (state q) x]
        have : out 11286 (state q) (low x) < 2 := Nat.mod_lt _ (by decide)
        omega
      rw [lo,hi,allowed]
      simp only [Bool.true_and, Bool.and_left_comm]
    · simp [allowed]

private theorem transfer (qs : List Q) (n x : Nat) (h : test qs n x = true) :
    legal qs (low x) = true ∧ test (move qs n (low x)) (n-1) (x/2) = true := by
  rw [wire] at h
  exact Bool.and_eq_true_iff.mp h

private def safeWires : Nat → List Q → Nat → Bool
  | 0, _, _ => true
  | n+1, qs, x => legal qs (low x) && safeWires n (move qs 0 (low x)) (x/2)

private theorem checked_wires (n : Nat) (qs : List Q) (x : Nat)
    (h : test qs 0 x = true) : safeWires n qs x = true := by
  induction n generalizing qs x with
  | zero => rfl
  | succ n ih =>
    have step := transfer qs 0 x h
    exact Bool.and_eq_true_iff.mpr ⟨step.1,ih _ _ step.2⟩


/-! ## Finite certificate

The index is the number of scanners not yet started. The last layer
(index 0) contains 107 stacks. It is enough to check closure and
exclusion of a terminal one. Minimality of this list is irrelevant. -/

private def stacks : Nat → List (List Q)
  | 0 =>
    [[0,0,0,0,0,0], [0,0,0,0,0,1], [0,0,0,0,0,2], [0,0,0,0,0,3], [0,0,0,0,0,4],
      [0,0,0,0,1,1], [0,0,0,0,1,2], [0,0,0,0,2,0], [0,0,0,0,2,3], [0,0,0,0,3,0],
      [0,0,0,0,4,1], [0,0,0,1,1,1], [0,0,0,1,1,2], [0,0,0,1,2,0], [0,0,0,2,0,1],
      [0,0,0,2,0,2], [0,0,0,2,3,0], [0,0,0,3,0,0], [0,0,0,3,0,1], [0,0,0,3,0,3],
      [0,0,0,4,1,4], [0,0,1,1,1,1], [0,0,1,1,1,4], [0,0,1,1,2,0], [0,0,1,2,0,2],
      [0,0,2,0,0,2], [0,0,2,0,2,0], [0,0,2,3,0,0], [0,0,3,0,0,1], [0,0,3,0,0,3],
      [0,0,3,0,1,1], [0,0,3,0,3,0], [0,0,4,1,4,1], [0,1,1,1,1,4], [0,1,1,1,4,1],
      [0,1,2,0,2,0], [0,2,0,0,2,0], [0,2,0,0,4,1], [0,2,0,2,0,0], [0,2,0,2,0,1],
      [0,2,0,2,0,2], [0,2,0,2,0,4], [0,2,0,2,3,0], [0,2,0,4,1,1], [0,2,0,4,1,4],
      [0,2,3,0,0,0], [0,2,3,0,3,0], [0,3,0,0,0,0], [0,3,0,0,0,2], [0,3,0,0,3,0],
      [0,3,0,1,1,1], [0,3,0,3,0,0], [0,3,0,3,0,1], [0,3,0,3,0,3], [0,4,1,4,1,1],
      [1,1,1,1,1,1], [1,1,1,1,1,2], [1,1,1,1,1,4], [1,1,1,1,2,0], [1,1,1,1,2,3],
      [1,1,1,1,4,1], [1,1,1,2,0,2], [1,1,1,2,0,4], [1,1,1,2,3,0], [1,1,1,4,1,1],
      [1,1,1,4,1,2], [1,1,1,4,1,4], [1,1,2,0,2,0], [1,1,2,0,4,1], [1,1,2,3,0,3],
      [1,1,4,1,1,4], [1,1,4,1,2,0], [1,1,4,1,4,1], [1,2,0,2,0,0], [1,2,0,4,1,1],
      [1,2,3,0,3,0], [1,4,1,1,4,1], [1,4,1,4,1,1], [1,4,1,4,1,2], [1,4,1,4,1,4],
      [2,0,0,2,0,0], [2,0,0,4,1,1], [2,0,2,0,0,2], [2,0,2,0,0,4], [2,0,2,0,2,0],
      [2,0,2,0,2,3], [2,0,2,0,4,1], [2,0,2,3,0,0], [2,0,2,3,0,1], [2,0,2,3,0,3],
      [2,0,4,1,4,1], [2,3,0,0,0,2], [2,3,0,3,0,0], [3,0,0,0,0,2], [3,0,0,0,2,0],
      [3,0,0,3,0,0], [3,0,1,1,1,4], [3,0,3,0,0,0], [3,0,3,0,0,1], [3,0,3,0,0,3],
      [3,0,3,0,1,1], [3,0,3,0,1,2], [3,0,3,0,3,0], [4,1,1,4,1,1], [4,1,4,1,1,4],
      [4,1,4,1,2,0], [4,1,4,1,4,1]]
  | 1 =>
    [[0,0,0,0,0], [0,0,0,0,1], [0,0,0,2,0], [0,0,1,1,1], [0,0,2,0,1],
      [0,0,3,0,0], [0,0,4,1,1], [0,1,1,2,0], [0,2,0,2,0], [0,2,3,0,0],
      [0,3,0,0,1], [1,1,1,1,1], [1,1,1,2,0], [1,1,4,1,1], [1,2,0,2,0],
      [1,4,1,2,0], [2,0,0,2,0], [2,0,2,0,1], [2,0,4,1,1], [3,0,1,1,1],
      [3,0,3,0,0], [4,1,4,1,1]]
  | 2 =>
    [[0,0,0,0], [0,0,0,1], [0,0,2,0], [0,1,1,1], [0,2,0,1],
      [0,3,0,0], [0,4,1,1], [1,1,1,1], [1,1,2,0], [1,4,1,1],
      [2,0,2,0], [2,3,0,0], [3,0,0,1], [4,1,2,0]]
  | 3 =>
    [[0,0,0], [0,0,1], [0,2,0], [1,1,1], [1,2,0],
      [2,0,1], [3,0,0], [4,1,1]]
  | 4 =>
    [[0,0], [0,1], [1,1], [2,0]]
  | 5 =>
    [[0], [1]]
  | 6 =>
    [[]]
  | _ => []


private def Cert (n : Nat) (qs : List Q) : Prop :=
  (∀ b, legal qs b = true → move qs n b ∈ stacks (n-1)) ∧
  (n = 0 → safeWires 6 qs 1 = false)

private instance (n : Nat) (qs : List Q) : Decidable (Cert n qs) := by
  unfold Cert; infer_instance

set_option maxHeartbeats 4000000 in
private theorem certificate : ∀ n : Fin 7, ∀ qs ∈ stacks n.val, Cert n.val qs := by
  decide +kernel


private theorem width {x n : Nat} (hn : n < 7) {qs : List Q}
    (mem : qs ∈ stacks n) (h : test qs n x = true) : x < 2^n := by
  induction x using Nat.strongRecOn generalizing n qs with
  | ind x ih =>
    by_cases z : x = 0
    · subst x
      exact Nat.two_pow_pos n
    have c : Cert n qs := certificate ⟨n,hn⟩ _ mem
    obtain ⟨ok,more⟩ := transfer qs n x h
    have tail := ih (x/2) (by omega) (by omega : n-1 < 7) (c.1 _ ok) more
    cases n with
    | zero =>
      have x1 : x = 1 := by simp only [Nat.zero_sub, Nat.pow_zero] at tail; omega
      subst x
      have t := checked_wires 6 _ _ h
      rw [c.2 rfl] at t
      contradiction
    | succ k =>
      rw [Nat.pow_succ]
      rw [Nat.add_sub_cancel] at tail
      omega

private theorem six_width {x : Nat} (h : quiet 6 x = true) : x < 64 :=
  width (n := 6) (qs := []) (by decide) (by decide) h

private theorem quiet_small (x : Nat) :
    quiet 6 x = true ↔ x < 8 ∨ x = 14 := by
  have finite : ∀ i : Fin 64, quiet 6 i.val = true ↔ i.val < 8 ∨ i.val = 14 :=
    by decide +kernel
  by_cases lt : x < 64
  · exact finite ⟨x,lt⟩
  · exact ⟨fun h => (lt (six_width h)).elim, by omega⟩

/-- A block of observations of the actual orbit with no R escape. -/
def Quiet (x n : Nat) : Prop :=
  ∀ t, t < n → R (R (run 11286 x t)) = run 11286 x t

private theorem quiet_iff (x n : Nat) : Quiet x n ↔ quiet n x = true := by
  induction n generalizing x with
  | zero => simp [Quiet,quiet]
  | succ n ih =>
    rw [quiet, Bool.and_eq_true_iff, ← ih, parser, Bool.not_eq_true',
      ← square_return_iff]
    constructor
    · intro h
      refine ⟨h 0 (by omega), ?_⟩
      intro t ht
      have v := h (1+t) (by omega)
      rw [run_add] at v
      exact v
    · rintro ⟨a,b⟩ (_|t) ht
      · exact a
      · rw [Nat.add_comm, run_add]
        exact b t (by omega)

theorem six_iff (x : Nat) : Quiet x 6 ↔ x < 8 ∨ x = 14 := by
  rw [quiet_iff,quiet_small]

theorem thirteen_iff (x : Nat) : Quiet x 13 ↔ x < 2 := by
  have finite : ∀ i : Fin 15, quiet 13 i.val = true ↔ i.val < 2 := by decide +kernel
  constructor
  · intro h
    have a : Quiet x 6 := fun t ht => h t (by omega)
    have b := (six_iff x).mp a
    exact (finite ⟨x,by omega⟩).mp ((quiet_iff _ _).mp h)
  · intro lt
    exact (quiet_iff _ _).mpr ((finite ⟨x,by omega⟩).mpr lt)

theorem sharp : Quiet 14 12 ∧ EscapesR (run 11286 14 12) := by
  rw [quiet_iff, escapes_iff]
  decide +kernel

private theorem fires_of_not_quiet {x n : Nat} (h : ¬ Quiet x n) :
    ∃ t, t < n ∧ EscapesR (run 11286 x t) := by
  apply Classical.byContradiction
  intro no
  apply h
  intro t ht
  rcases dichotomy (run 11286 x t) with ⟨_,ret⟩ | ⟨_,esc⟩
  · exact ret
  · exact (no ⟨t,ht,esc⟩).elim

private theorem injective_run (s : Nat) :
    Function.Injective (fun x => run 11286 x s) := by
  induction s with
  | zero => exact fun _ _ h => h
  | succ s ih =>
    have ht := (SmallMachinePermutation.bijection (c := 11286) (.inl rfl)).1
    exact fun _ _ h => ih (ht h)

private theorem fixed (x s : Nat) (h : x < 2) : run 11286 x s = x := by
  have step : tick 11286 x = x :=
    (by decide +kernel : ∀ i : Fin 2, tick 11286 i.val = i.val) ⟨x,h⟩
  induction s with
  | zero => rfl
  | succ s ih => rw [run, ih, step]

/-- Every thirteen consecutive observations on every nontrivial orbit
include an integer from which R alone would escape. -/
theorem every_thirteen (x s : Nat) (h : 2 ≤ x) :
    ∃ t, t < 13 ∧ EscapesR (run 11286 x (s+t)) := by
  have ne : ¬ Quiet (run 11286 x s) 13 := by
    intro q
    have lt := (thirteen_iff _).mp q
    have eq : run 11286 x s = x := injective_run s (fixed _ s lt)
    omega
  obtain ⟨t,lt,e⟩ := fires_of_not_quiet ne
  exact ⟨t,lt,by rw [run_add]; exact e⟩

private theorem small_orbit (x s : Nat) (q : Quiet (run 11286 x s) 6) :
    x < 2 ∨ ∃ i : Fin 13, run 11286 14 i.val = x := by
  let short (y : Nat) := y < 2 ∨ ∃ i : Fin 13, run 11286 14 i.val = y
  have at_end : short (run 11286 x s) := by
    have c := (six_iff _).mp q
    exact (by decide +kernel : ∀ i : Fin 15, i.val < 8 ∨ i.val = 14 →
      i.val < 2 ∨ ∃ j : Fin 13, run 11286 14 j.val = i.val) ⟨_, by omega⟩ c
  have back (z : Nat) (h : short (tick 11286 z)) : short z := by
    have inj := (SmallMachinePermutation.bijection (c := 11286) (.inl rfl)).1
    rcases h with lt | ⟨i,hi⟩
    · have e : tick 11286 z = z := inj (fixed _ 1 lt)
      exact .inl (by omega)
    · have pred : ∀ i : Fin 13, ∃ j : Fin 13,
          tick 11286 (run 11286 14 j.val) = run 11286 14 i.val := by decide +kernel
      obtain ⟨j,hj⟩ := pred i
      exact .inr ⟨j,inj (hj.trans hi)⟩
  clear q
  induction s with
  | zero => exact at_end
  | succ s ih => exact ih (back _ at_end)

/-- Outside the fixed points and the 13-cycle through 14, six suffice. -/
theorem every_six (x s : Nat) (h : 2 ≤ x)
    (outside : ∀ i : Fin 13, run 11286 14 i.val ≠ x) :
    ∃ t, t < 6 ∧ EscapesR (run 11286 x (s+t)) := by
  have ne : ¬ Quiet (run 11286 x s) 6 := by
    intro q
    rcases small_orbit x s q with lt | ⟨i,e⟩
    · omega
    · exact outside i e
  obtain ⟨t,lt,e⟩ := fires_of_not_quiet ne
  exact ⟨t,lt,by rw [run_add]; exact e⟩

theorem sharp_six :
    (∀ i : Fin 13, run 11286 14 i.val ≠ 3770) ∧
    Quiet 3770 5 ∧ EscapesR (run 11286 3770 5) := by
  rw [quiet_iff, escapes_iff]
  decide +kernel

/-! ## Five quiet observations at arbitrarily large widths

With five scanners the low-first block 010111 brings the stack to
[4,1,1,4,1]. Each subsequent copy returns the stack to that same state.
At the end the stack allows the all-zero tail. -/

private theorem wire_put (qs : List Q) (n : Nat) (b : Bit) (bs : Word) (x : Nat) :
    test qs n (put (b::bs) x) = (legal qs b && test (move qs n b) (n-1) (put bs x)) := by
  have h : put (b::bs) x / 2 = put bs x := by rw [put]; omega
  rw [wire, low_put, h]

private def loopStack : List Q := [4,1,1,4,1]

private theorem block (x : Nat) :
    test [] 5 (58+64*x) = test loopStack 0 x ∧
    test loopStack 0 (58+64*x) = test loopStack 0 x := by
  have h : 58+64*x = put [0,1,0,1,1,1] x := by
    change 58+64*x = 0+2*(1+2*(0+2*(1+2*(1+2*(1+2*x)))))
    omega
  rw [h]
  simp only [wire_put]
  exact ⟨rfl,rfl⟩

/-- Exactly k+1 copies of the block 010111, written low first. -/
def family : Nat → Nat
  | 0 => 58
  | k+1 => 58+64*family k

private theorem stack_ok (k : Nat) : test loopStack 0 (family k) = true := by
  induction k with
  | zero => decide +kernel
  | succ k ih => rw [family, (block _).2, ih]

theorem five_family (k : Nat) : Quiet (family k) 5 ∧ k+58 ≤ family k := by
  constructor
  · rw [quiet_iff]
    change test [] 5 (family k) = true
    cases k with
    | zero => decide +kernel
    | succ k => rw [family, (block _).1, stack_ok]
  · induction k with
    | zero => decide
    | succ k ih => rw [family]; omega

theorem trigger_after_five (k : Nat) : EscapesR (run 11286 (family k) 5) := by
  have h := five_family k
  rcases dichotomy (run 11286 (family k) 5) with ⟨_,ret⟩ | ⟨_,esc⟩
  · have q : Quiet (family k) 6 := by
      intro t ht
      by_cases e : t = 5
      · subst t; exact ret
      · exact h.1 _ (by omega)
    have bad := (six_iff _).mp q
    omega
  · exact esc

end SmallMachine11286Firing
