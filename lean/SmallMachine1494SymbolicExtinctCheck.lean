import SmallMachine1494SymbolicRecord

/-!
# First record gaps at most nine stop before level 44

The checker for Claude's computation in claude/review/checks/rigidity/lifttree.
The data in SmallMachine1494SymbolicExtinct are untrusted upper bounds on
reachable sets. At each tick, both successors must either hit the record
threshold at a listed row, be too low to reach it in the remaining ticks,
or occur in the next pool. The final pool must be empty.

The proof checks a claimed whole scan in parallel using natural-number
bit operations. It needs no assumption about the capacity of a packed
field or the completeness of the supplied lists.
-/

namespace SmallMachine1494Symbolic
open SmallMachineSlow SmallMachine1494Free

namespace Extinct

-- A nonzero state flips the bit. State B at the next bit means that
-- both input and output were 1. State C means an output 1 from B.
private def flip (q : State) : Nat := if q.val == 0 then 0 else 1
private def isB (q : State) : Nat := q.val % 2
-- The low bit of each state mask is supplied by the starting state.
-- B occurs one position after x & y. C follows B with output one.
-- Shifting the union of these two conditions gives the flip mask.
private def mask (q : State) (x y : Nat) : Nat :=
  (x &&& y) ||| ((isB q + 2 * (x &&& y)) &&& y)

-- The output stream is the input stream XOR that flip mask.
private def checked (q : State) (x y : Nat) : Prop :=
  x ^^^ y = flip q + 2 * mask q x y

private theorem sound {q : State} {x y : Nat} (h : checked q x y) :
    scan 1494 q x = y := by
  generalize size : x + y = n
  induction n using Nat.strongRecOn generalizing x y q with
  | ind n ih =>
    unfold checked at h
    have hf : flip q < 2 := by unfold flip; split <;> decide
    have hb : isB q < 2 := Nat.mod_lt _ (by decide)
    have lo : (low x).val ^^^ (low y).val = flip q := by
      have h' := congrArg (· % 2^1) h
      dsimp only at h'
      rw [Nat.xor_mod_two_pow] at h'
      change x%2 ^^^ y%2 = _
      exact h'.trans (by simp only [Nat.pow_one]; omega)
    have row : ∀ (s : State) (a b : Bit), a.val ^^^ b.val = flip s →
        out 1494 s a = b.val ∧
        flip (next 1494 s a) = ((a.val &&& b.val) ||| (isB s &&& b.val)) ∧
        isB (next 1494 s a) = a.val &&& b.val := by decide +kernel
    obtain ⟨bit,fl,b⟩ := row q _ _ lo
    by_cases zero : x + y = 0
    · have zx : x = 0 := by omega
      have zy : y = 0 := by omega
      subst x y
      have qa : q = 0 := (by decide +kernel : ∀ s : State, out 1494 s (low 0) = (low 0).val → s = 0) q bit
      rw [qa]; decide +kernel
    have hi : checked (next 1494 q (low x)) (x/2) (y/2) := by
      have h' := congrArg (· / 2) h
      dsimp only at h'
      rw [Nat.xor_div_two] at h'
      unfold checked
      rw [h', show (flip q + 2 * mask q x y)/2 = mask q x y by omega]
      conv => lhs; rw [← Nat.mod_add_div (mask q x y) 2]
      unfold mask
      rw [fl, b, Nat.or_div_two, Nat.and_div_two, Nat.and_div_two,
        show (isB q + 2 * (x &&& y))/2 = x &&& y by omega]
      change ((_ ||| _) % 2^1) + 2 * _ = _
      rw [Nat.or_mod_two_pow, Nat.and_mod_two_pow, Nat.and_mod_two_pow,
        show (isB q + 2 * (x &&& y))%2^1 = isB q by rw [Nat.pow_one]; omega]
      have xy := Nat.mod_add_div (x &&& y) (2^1)
      rw [Nat.and_mod_two_pow, Nat.and_div_two_pow] at xy
      simp only [low, Nat.pow_one] at xy ⊢
      rw [xy]
    rw [scan_step (by decide : Flushes 1494), bit, ih _ (by omega) hi rfl]
    exact Nat.mod_add_div y 2

-- A pool is a count and a natural packing its rows at 48 bits each.
-- Each transition hint gives the full scan (48 bits) and a destination
-- index (16 bits). The checks never assume that the fields suffice.
abbrev Pool := Nat × Nat

private def get (pool : Pool) (i : Nat) : Nat :=
  (pool.2 >>> (48*i)) % (2^48)

def Mem (pool : Pool) (x : Nat) := ∃ i, i < pool.1 ∧ get pool i = x

private def atIndex (pool : Pool) (i x : Nat) : Bool :=
  i < pool.1 && get pool i == x

private def edge (w d : Nat) (hits rest : Pool) (x : Nat) (q : State) (hint : Nat) : Bool :=
  let y := hint % (2^48)
  let i := (hint >>> 48) % (2^16)
  let z := y / 2
  ((x ^^^ y) == flip q + 2 * mask q x y) &&
   (if z ≥ 2^w then atIndex hits i z
    else if d ≤ w ∧ z < 2^(w-d) then true
    else atIndex rest i z)

private def all : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | i+1, f => f i && all i f

/-- Each tick supplies an array of hint pairs for the two controls
and a fresh pool of unfinished rows. A hint index points into either
the set of new records or the unfinished pool. -/
def verify (w : Nat) (hits : Pool) : Nat → Pool → List (Nat × Pool) → Bool
  | 0, pool, _ => pool.1 == 0
  | _+1, _, [] => false
  | d+1, pool, (hints,rest) :: tail =>
    all pool.1 (fun i =>
      let x := get pool i
      (x < 2^w) &&
      edge w d hits rest x 0 (hints >>> (128*i)) &&
      edge w d hits rest x 1 (hints >>> (128*i+64))) &&
    verify w hits d rest tail

private theorem all_sound {n : Nat} {f : Nat → Bool} (h : all n f = true)
    (i : Nat) (lt : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [all, Bool.and_eq_true] at h
    by_cases eq : i = n
    · exact eq.symm ▸ h.1
    exact ih h.2 (by omega)

private theorem at_sound {p : Pool} {i x : Nat} (h : atIndex p i x = true) : Mem p x := by
  simp only [atIndex, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨i,h⟩

-- At most one extra bit per tick. This discards rows too small to hit.
private theorem width {h d x y n : Nat} (p : Within h d x y) (lt : x < 2^n) :
    h < 2^(n+d) := by
  induction p generalizing n with
  | hit reached =>
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt reached lt)
      (Nat.pow_le_pow_right (by decide) (by omega))
  | @step d x y z _ s _ ih =>
    have hi := s.project n
    rw [Nat.div_eq_of_lt lt] at hi
    have below : y / 2^n < 2 := by
      rcases hi with e | e
      · rw [e]; decide +kernel
      · rw [e]; decide +kernel
    have small : y < 2^(n+1) := by
      rw [Nat.pow_succ', ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      exact below
    rw [show n + (d+1) = n+1+d by omega]
    exact ih small

private theorem edge_sound {w d x hint t : Nat} {hits rest : Pool} {q : State}
    (ok : edge w d hits rest x q hint = true)
    (next : ∀ y, Mem rest y → Within (2^w) d y t → Mem hits t)
    (path : Within (2^w) d (g q x) t) : Mem hits t := by
  simp only [edge, Bool.and_eq_true, beq_iff_eq] at ok
  have scanEq := sound (q := q) (x := x) (y := hint % (2^48)) ok.1
  rw [g, scanEq] at path
  obtain ⟨_,whereTo⟩ := ok
  split at whereTo
  · rename_i big
    cases path with
    | hit => exact at_sound whereTo
    | step lt => omega
  · split at whereTo
    · rename_i tiny
      have less := width path tiny.2
      rw [Nat.sub_add_cancel tiny.1] at less
      exact False.elim (Nat.lt_irrefl _ less)
    · exact next _ (at_sound whereTo) path

private theorem verify_sound {w d x t : Nat} {hits pool : Pool} {hints : List (Nat × Pool)}
    (ok : verify w hits d pool hints = true)
    (mem : Mem pool x) (path : Within (2^w) d x t) : Mem hits t := by
  induction d generalizing x pool hints with
  | zero =>
    obtain ⟨i,lt,_⟩ := mem
    simp only [verify, beq_iff_eq] at ok
    omega
  | succ d ih =>
    cases hints with
    | nil => contradiction
    | cons data hints =>
      rcases data with ⟨info,rest⟩
      rw [verify, Bool.and_eq_true] at ok
      obtain ⟨i,lt,rfl⟩ := mem
      have both := all_sound ok.1 i lt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at both
      cases path with
      | hit big => exact False.elim (Nat.not_le_of_lt both.1.1 big)
      | step _ s past =>
        rcases s with rfl | rfl
        · exact edge_sound both.1.2 (fun _ => ih ok.2) past
        · exact edge_sound both.2 (fun _ => ih ok.2) past

/-- A successful check propagates the enclosing set to the next record. -/
theorem advance {k : Nat} {pool hits : Pool} (hints : List (Nat × Pool))
    (ok : verify (k+1) hits 9 pool hints = true)
    (prev : ∀ x, Record 9 k x → Mem pool x) :
    ∀ x, Record 9 (k+1) x → Mem hits x := by
  intro x hx
  cases hx with
  | next p path => exact verify_sound ok (prev _ p) path

def p0 : Pool := (1,1)
theorem level0 : ∀ x, Record 9 0 x → Mem p0 x := by
  intro x hx
  cases hx
  exact ⟨0, by decide, rfl⟩

end Extinct
end SmallMachine1494Symbolic
