import OELRoutes

/-!
# Parallel kernel replay of scanner 14031

Each step of a proposed path is one 432-bit field in a natural number.
The low field holds the first input. The top three bits of each field must
be zero, leaving 429 bits for the actual input. These spare bits keep carries
inside a field. The bounds constrain witnesses only.

Let X be the packed inputs and N the packed successors. M has one bit at the
bottom of each field. Restore the dropped output of state 0 (the complement
of the input low bit) to get the raw outputs Y. The mask P marks state 0.
After the first bit of each field this state occurs precisely after an input
1 that emitted 1. State 1 occurs precisely after state 0 emits 1. These are
the two states that complement the input bit. This gives the final equality
in `checks`. The first test checks the spare bits, and adding G-1 in every
field sets the G bit exactly in the nonzero input fields.

`eq_scan` derives one scan from the bit equations. `peel` extracts one
legal step at a time from the packed checks. `segment` prepends a verified
path segment to a known first entrance, with no earlier zero possible.
-/

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1000000

namespace OELRoutePacked
open SmallMachineSlow OELRoutes

private abbrev B : Nat := 2^432
private abbrev G : Nat := 2^429
private def marker (t : Nat) : Nat := (B^t - 1) / (B-1)

private def checks (M X N : Nat) : Bool :=
  let Y := 2*N + (M ^^^ (X &&& M))
  let P := M + 2*(X &&& Y)
  ((X ||| N) &&& ((7*G)*M)) == 0 &&
  ((X + (G-1)*M) &&& (G*M)) == G*M &&
  (X ^^^ Y) == (P ||| (2*(P &&& Y)))

/-- Check a proposed path of t positive steps from x to y.
The t packed inputs exclude y, which is supplied separately. -/
def valid (rows x y t : Nat) : Bool :=
  0 < t && x == rows % B && rows < B^t &&
    checks (marker t) rows ((rows + B^t * y) / B)

-- The positive segment 6 → 14 → 2. Change one item at a time, then
-- check the early zero on 1 → 0 → 1 and both field boundaries.
example : valid (6 + 14*B) 6 2 2 = true := by decide +kernel
example : valid (6 + 14*B) 6 2 1 = false := by decide +kernel
example : valid (6 + 14*B) 7 2 2 = false := by decide +kernel
example : valid (6 + 14*B) 6 1 2 = false := by decide +kernel
example : valid (6 + 13*B) 6 2 2 = false := by decide +kernel
example : valid 1 1 1 2 = false := by decide +kernel
example : valid (6 + 14*B + B*B) 6 2 2 = false := by decide +kernel
example : valid (6 + (14+G)*B) 6 2 2 = false := by decide +kernel

private def m0 (q : State) : Nat := if q = 0 then 1 else 0
private def m1 (q : State) : Nat := if q = 1 then 1 else 0
private def first (q : State) (x y : Nat) := m0 q + 2*(x &&& y)
private def second (q : State) (x y : Nat) := m1 q + 2*(first q x y &&& y)

private theorem step_table : ∀ (q : State) (u v : Bit),
    (u.val ^^^ v.val) = (m0 q ||| m1 q) →
      out 14031 q u = v.val ∧
      m0 (next 14031 q u) = (u.val &&& v.val) ∧
      m1 (next 14031 q u) = (m0 q &&& v.val) := by decide +kernel

private theorem eq_scan {q : State} {x y : Nat}
    (h : (x ^^^ y) = (first q x y ||| second q x y)) : scan 14031 q x = y := by
  by_cases hz : x+y=0
  · have : x=0 := by omega
    have : y=0 := by omega
    subst x y
    exact (show ∀ r : State, (0 ^^^ 0 : Nat) = (first r 0 0 ||| second r 0 0) →
      scan 14031 r 0 = 0 by decide +kernel) q h
  have h0 : m0 q < 2 := (show ∀ r, m0 r < 2 by decide) q
  have h1 : m1 q < 2 := (show ∀ r, m1 r < 2 by decide) q
  have lo : (first q x y)%2 = m0 q := by unfold first; omega
  have low1 : (second q x y)%2 = m1 q := by unfold second; omega
  have masks := congrArg (· % 2) h
  change (x ^^^ y) % 2^1 = (first q x y ||| second q x y) % 2^1 at masks
  rw [Nat.xor_mod_two_pow, Nat.or_mod_two_pow] at masks
  simp only [Nat.pow_one, lo, low1] at masks
  obtain ⟨outb, fst, snd⟩ := step_table q (low x) (low y) masks
  have hi0 : first q x y / 2 = first (next 14031 q (low x)) (x/2) (y/2) := by
    unfold first
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h0, Nat.zero_add, fst]
    have : (x &&& y)%2 = ((low x).val &&& (low y).val) := Nat.and_mod_two_pow (n:=1)
    exact (Nat.mod_add_div (x &&& y) 2).symm.trans (by rw [this, Nat.and_div_two])
  have hi1 : second q x y / 2 = second (next 14031 q (low x)) (x/2) (y/2) := by
    unfold second
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h1, Nat.zero_add, snd]
    have : (first q x y &&& y)%2 = (m0 q &&& (low y).val) := by
      rw [show (first q x y &&& y)%2 = ((first q x y)%2 &&& (low y).val)
        from Nat.and_mod_two_pow (n:=1), lo]
    exact (Nat.mod_add_div (first q x y &&& y) 2).symm.trans (by rw [this, Nat.and_div_two, hi0])
  have tail := congrArg (· / 2) h
  dsimp only at tail
  rw [Nat.xor_div_two, Nat.or_div_two, hi0, hi1] at tail
  rw [scan_step (by decide +kernel), outb, eq_scan tail]
  exact Nat.mod_add_div y 2
termination_by x+y
decreasing_by omega


private def Split (V v r : Nat) : Prop := V % B = v ∧ V / B = r

private theorem split (V : Nat) : Split V (V % B) (V / B) := ⟨rfl,rfl⟩

private theorem pack {V v r : Nat} (h : V = v + B*r) (hv : v < B) :
    Split V v r := by
  unfold Split
  rw [h, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide),
    Nat.mod_eq_of_lt hv, Nat.div_eq_of_lt hv, Nat.zero_add]
  exact ⟨rfl,rfl⟩

private theorem Split.eqn {V v r : Nat} (h : Split V v r) : V = v + B*r := by
  rw [← h.1, ← h.2, Nat.mod_add_div]

private theorem Split.plus {X x s Y y t : Nat} (a : Split X x s) (b : Split Y y t)
    (small : x+y < B) : Split (X+Y) (x+y) (s+t) :=
  pack (by rw [a.eqn, b.eqn, Nat.mul_add]; ac_rfl) small

private theorem Split.times {X x s : Nat} (a : Split X x s) (d : Nat) (small : d*x < B) :
    Split (d*X) (d*x) (d*s) :=
  pack (by rw [a.eqn, Nat.mul_add]; ac_rfl) small

private theorem Split.band {X x s Y y t : Nat} (a : Split X x s) (b : Split Y y t) :
    Split (X &&& Y) (x &&& y) (s &&& t) := by
  unfold Split
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow, a.1, a.2, b.1, b.2]
  exact ⟨rfl,rfl⟩

private theorem Split.bor {X x s Y y t : Nat} (a : Split X x s) (b : Split Y y t) :
    Split (X ||| Y) (x ||| y) (s ||| t) := by
  unfold Split
  rw [Nat.or_mod_two_pow, Nat.or_div_two_pow, a.1, a.2, b.1, b.2]
  exact ⟨rfl,rfl⟩

private theorem Split.bxor {X x s Y y t : Nat} (a : Split X x s) (b : Split Y y t) :
    Split (X ^^^ Y) (x ^^^ y) (s ^^^ t) := by
  unfold Split
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, a.1, a.2, b.1, b.2]
  exact ⟨rfl,rfl⟩

private theorem Split.same {X x s Y y t : Nat} (a : Split X x s) (b : Split Y y t)
    (h : X = Y) : x = y ∧ s = t := by
  subst Y
  exact ⟨a.1.symm.trans b.1,a.2.symm.trans b.2⟩

private theorem guarded {x : Nat} (hx : x < B) (h : x &&& (7*G) = 0) : x < G := by
  have h' : (x &&& (7*G)) / G = 0 := by rw [h, Nat.zero_div]
  rw [Nat.and_div_two_pow, Nat.mul_div_cancel _ (by decide)] at h'
  have hsmall : x / G < 2^3 := (Nat.div_lt_iff_lt_mul (by decide : 0 < G)).mpr hx
  have hz : x/G = 0 :=
    (Nat.mod_eq_of_lt hsmall).symm.trans ((Nat.and_two_pow_sub_one_eq_mod _ 3).symm.trans h')
  exact Nat.lt_of_div_eq_zero (by decide) hz

private theorem guarded_positive {x : Nat} (h : (x + (G-1)) &&& G = G) : 0 < x := by
  have h' : (x + (G-1)) &&& G ≤ x + (G-1) := Nat.and_le_left
  rw [h] at h'
  unfold G at h'
  omega


private theorem peel {M X N : Nat} (h : checks (1+B*M) X N = true) :
    0 < X%B ∧ tick 14031 (X%B) = N%B ∧ checks M (X/B) (N/B) = true := by
  simp only [checks, Bool.and_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨⟨bits, nz⟩, eqn⟩ := h
  have m : Split (1+B*M) 1 M := pack rfl (by decide)
  have sx := split X
  have sn := split N
  have zero : Split 0 0 0 := ⟨rfl,rfl⟩
  obtain ⟨lowBits, highBits⟩ := ((sx.bor sn).band
    (m.times (7*G) (by decide))).same zero bits
  rw [Nat.mul_one, Nat.and_or_distrib_right] at lowBits
  have lx := guarded (Nat.mod_lt X (show 0 < B by decide))
    (Nat.eq_zero_of_le_zero (lowBits ▸ Nat.left_le_or))
  have ln := guarded (Nat.mod_lt N (show 0 < B by decide))
    (Nat.eq_zero_of_le_zero (lowBits ▸ Nat.right_le_or))
  have g := m.times G (by decide)
  have gs := m.times (G-1) (by decide)
  have gsSmall : X%B+(G-1)*1 < B := by unfold G B at *; omega
  obtain ⟨lowNz, highNz⟩ := ((sx.plus gs gsSmall).band g).same g nz
  rw [Nat.mul_one, Nat.mul_one] at lowNz
  let y := 2*(N%B) + (1 ^^^ (X%B &&& 1))
  have parity : (1 ^^^ (X%B &&& 1)) < 2 :=
    Nat.xor_lt_two_pow (n:=1) (by decide)
      (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
  have hn : 2*(N%B) < B := by unfold G B at *; omega
  have ly : y < B := by unfold y; unfold G B at *; omega
  have sy := (sn.times 2 hn).plus (m.bxor (sx.band m)) ly
  have lx' : X%B &&& y < G := Nat.lt_of_le_of_lt Nat.and_le_left lx
  have lp : 1+2*(X%B &&& y) < B := by unfold B G at *; omega
  have lp2 : 2*(X%B &&& y) < B := by omega
  have sp := m.plus ((sx.band sy).times 2 lp2) lp
  have lp' : (1+2*(X%B &&& y)) &&& y ≤ 1+2*(X%B &&& y) := Nat.and_le_left
  have lq : 2*((1+2*(X%B &&& y)) &&& y) < B := by unfold B G at *; omega
  obtain ⟨lowEq, highEq⟩ := (sx.bxor sy).same (sp.bor ((sp.band sy).times 2 lq)) eqn
  have e : scan 14031 0 (X%B) = y := by
    apply eq_scan
    simp only [second, first, show m0 0 = 1 by decide, show m1 0 = 0 by decide, Nat.zero_add]
    exact lowEq
  refine ⟨guarded_positive lowNz, ?_, ⟨highBits, highNz⟩, highEq⟩
  rw [tick, e]
  unfold y
  omega


private theorem marker_succ (t : Nat) : marker (t+1) = 1 + B*marker t := by
  suffices fact : ∀ n, (B^n-1 = (B-1)*marker n) ∧
      marker (n+1) = 1 + B*marker n from (fact t).2
  have step (n : Nat) (ih : B^n-1 = (B-1)*marker n) :
      B^(n+1)-1 = (B-1)*(1+B*marker n) := by
    have h := Nat.pow_pos (n:=n) (by decide : 0 < B)
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (B-1) B, ← ih,
      Nat.mul_comm B, Nat.sub_mul]
    unfold B at *
    omega
  have rec' (n : Nat) (ih : B^n-1 = (B-1)*marker n) :
      marker (n+1) = 1+B*marker n :=
    Nat.div_eq_of_eq_mul_right (by decide) (step n ih)
  intro n
  induction n with
  | zero =>
    have zero : B^0 - 1 = (B-1)*marker 0 := by decide +kernel
    exact ⟨zero, rec' 0 zero⟩
  | succ n ih =>
    have same := (step n ih.1).trans (congrArg ((B-1)*·) ih.2.symm)
    exact ⟨same, rec' _ same⟩

private theorem run_head (x t : Nat) :
    run 14031 x (t+1) = run 14031 (tick 14031 x) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (tick 14031) ih

private theorem extend {x y t e : Nat} (pos : 0 < x) (tickEq : tick 14031 x = y)
    (tail : Via y t e) : Via x (t+1) e := by
  subst y
  obtain ⟨ht, hzero, hlast, hprev⟩ := tail
  refine ⟨by omega, (run_head x t).trans hzero, ?_, ?_⟩
  · rw [Nat.add_sub_cancel, show t = t-1+1 by omega, run_head]
    exact hlast
  · intro i hi
    cases i with
    | zero => exact pos
    | succ i => rw [run_head]; exact hprev _ (by omega)

private theorem segment' {X y t e u : Nat} (size : X < B^t)
    (h : checks (marker t) X ((X+B^t*y)/B) = true) (tail : Via y u e) :
    Via ((X+B^t*y) % B) (t+u) e := by
  induction t generalizing X with
  | zero =>
    have hz : X = 0 := by simpa using size
    subst X
    simp only [marker, checks, Nat.pow_zero, Nat.sub_self, Nat.zero_div, Nat.one_mul,
      Nat.zero_add, Nat.zero_and, Nat.zero_xor, Nat.mul_zero, Nat.zero_or, Nat.or_zero,
      Nat.xor_zero, Bool.and_eq_true, beq_iff_eq, Nat.add_zero] at h
    have hy : y / B = 0 := by omega
    simpa [Nat.mod_eq_of_lt (Nat.lt_of_div_eq_zero (by decide : 0 < B) hy)]
  | succ t ih =>
    rw [marker_succ] at h
    rw [Nat.pow_succ', Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide)] at h
    obtain ⟨pos, step, rest⟩ := peel h
    have size' : X/B < B^t := (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr
      (by rw [← Nat.pow_succ]; exact size)
    rw [Nat.pow_succ', Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.succ_add]
    exact extend pos step (ih size' rest)

/-- Extend a known first entrance by a checked positive segment. -/
theorem segment {x y t e u : Nat} (rows : Nat) (h : valid rows x y t = true)
    (tail : Via y u e) : Via x (t+u) e := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨pos,rfl⟩,size⟩, good⟩ := h
  have via' := segment' size good tail
  cases t with
  | zero => omega
  | succ t =>
    rw [Nat.pow_succ', Nat.mul_assoc, Nat.add_mul_mod_self_left] at via'
    exact via'

/-- Only 1 and 2 are used as terminal inputs in these certificates. -/
theorem terminal {e : Nat} (h : e = 1 ∨ e = 2) : Via e 1 e := by
  apply reaches_sound
  rcases h with rfl|rfl <;> decide +kernel

/-- A packed path ending at 1 or 2 certifies the next tick as the first zero. -/
theorem via {x t e : Nat} (rows : Nat) (h : valid rows x e t = true) (he : e = 1 ∨ e = 2) :
    Via x (t+1) e := segment rows h (terminal he)

end OELRoutePacked
