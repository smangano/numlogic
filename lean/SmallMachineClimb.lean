import SmallMachineEveryTick

/-!
# Climbing families: one block is used up while another grows

A family is `low A^j mid B^t high`, least significant bit first. One tick
maps it letter by letter to another family with the same counts, one bit
shorter at the bottom. After `p` ticks the result is conjugated back to the
blocks `A` and `B`, with different numbers of copies absorbed in the low and
high words. See `notes/small-machine-payback.md`, Section 5, and
`claude/machines/ramp.py` for discovery.
-/

namespace SmallMachineClimb
open SmallMachineSlow SmallMachinePump SmallMachineEveryTick

structure Family where
  low : Word
  A : Word
  mid : Word
  B : Word
  high : Word
deriving DecidableEq

def Family.at (f : Family) (j t : Nat) : Nat :=
  put f.low (copies f.A j (put f.mid (copies f.B t (put f.high 0))))

def flushWord (c : Nat) (q : State) : Word :=
  [⟨out c q 0, Nat.mod_lt _ (by decide)⟩, ⟨out c (next c q 0) 0, Nat.mod_lt _ (by decide)⟩]

theorem put_flushWord (c : Nat) (q : State) : put (flushWord c q) 0 = flush c q := by
  simp [flushWord, put, flush]

/-- The family one tick later, if both blocks return the scan to its state. -/
def image (c : Nat) (f : Family) : Option Family :=
  if f.low ≠ [] ∧ finish c (finish c 0 f.low) f.A = finish c 0 f.low ∧
      finish c (finish c (finish c 0 f.low) f.mid) f.B = finish c (finish c 0 f.low) f.mid then
    some ⟨(emit c 0 f.low).tail, emit c (finish c 0 f.low) f.A, emit c (finish c 0 f.low) f.mid,
      emit c (finish c (finish c 0 f.low) f.mid) f.B,
      emit c (finish c (finish c 0 f.low) f.mid) f.high ++
        flushWord c (finish c (finish c (finish c 0 f.low) f.mid) f.high)⟩
  else none

theorem put_tail_half (w : Word) (h : w ≠ []) (z : Nat) : put w z / 2 = put w.tail z := by
  cases w with
  | nil => contradiction
  | cons b bs => rw [put, List.tail_cons]; have := b.isLt; omega

theorem emit_ne_nil (c : Nat) (q : State) {w : Word} (h : w ≠ []) : emit c q w ≠ [] := by
  cases w with
  | nil => contradiction
  | cons b bs => simp [emit]

theorem image_sound {c : Nat} (hf : Flushes c) {f g : Family} (h : image c f = some g)
    (j t : Nat) : tick c (f.at j t) = g.at j t := by
  unfold image at h
  split at h
  · rename_i hc
    obtain ⟨hne, loopA, loopB⟩ := hc
    cases h
    unfold tick Family.at
    rw [scan_put hf, scan_copies hf loopA, scan_put hf, scan_copies hf loopB, scan_put hf,
      scan_zero, put_tail_half _ (emit_ne_nil c 0 hne), put_append, put_flushWord]
  · cases h

def images (c : Nat) : Nat → Family → Option Family
  | 0, f => some f
  | p+1, f => (image c f).bind (images c p)

theorem images_sound {c : Nat} (hf : Flushes c) (p : Nat) {f g : Family}
    (h : images c p f = some g) (j t : Nat) : run c (f.at j t) p = g.at j t := by
  induction p generalizing f with
  | zero => cases h; rfl
  | succ p ih =>
    rw [images] at h
    cases hi : image c f with
    | none => rw [hi] at h; cases h
    | some k =>
      rw [hi] at h
      rw [Nat.add_comm, run_add]
      change run c (tick c (f.at j t)) p = _
      rw [image_sound hf hi]
      exact ih h

/-- Move a word up through a repeated block. -/
theorem conj {u v s : Word} (eq : u ++ s = s ++ v) (m z : Nat) :
    copies u m (put s z) = put s (copies v m z) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [copies, ih, ← put_append, eq, put_append, copies]

def rep (w : Word) : Nat → Word
  | 0 => []
  | n+1 => w ++ rep w n

theorem put_rep (w : Word) (n z : Nat) : put (rep w n) z = copies w n z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep, put_append, ih, copies]

theorem copies_add (w : Word) (a b z : Nat) : copies w (a+b) z = copies w a (copies w b z) := by
  induction a with
  | zero => simp [copies]
  | succ a ih => rw [Nat.succ_add, copies, ih, copies]

/-- The base family with copies of the blocks written out: `x` of `A` in the low word,
`u` of `A` and `v` of `B` in the middle word, `y` of `B` in the high word. -/
def pad (f : Family) (x u v y : Nat) : Family :=
  ⟨f.low ++ rep f.A x, f.A, rep f.A u ++ (f.mid ++ rep f.B v), f.B, rep f.B y ++ f.high⟩

theorem pad_at (f : Family) (x u v y j t : Nat) :
    (pad f x u v y).at j t = f.at (x + (j + u)) (v + (t + y)) := by
  simp only [pad, Family.at, put_append, put_rep, copies_add]

structure Cert where
  code : Nat
  base : Family
  p : Nat
  x0 : Nat
  u0 : Nat
  v0 : Nat
  y0 : Nat
  x1 : Nat
  u1 : Nat
  v1 : Nat
  y1 : Nat
  s1 : Word
  s2 : Word

/-- Copies of `A` and of `B` written out before and after a round. -/
def Cert.X0 (k : Cert) := k.x0 + k.u0
def Cert.Y0 (k : Cert) := k.v0 + k.y0
def Cert.X1 (k : Cert) := k.x1 + k.u1
def Cert.Y1 (k : Cert) := k.v1 + k.y1

/-- After `p` ticks the padded family before is the padded family after: the word `s1`
moves from the middle word into the low word, and `s2` from the high word into the
middle word, each commuting past the image of its block. -/
def Cert.ok (k : Cert) : Bool :=
  decide (Flushes k.code) &&
  match images k.code k.p (pad k.base k.x0 k.u0 k.v0 k.y0) with
  | none => false
  | some g =>
    let goal := pad k.base k.x1 k.u1 k.v1 k.y1
    g.A ++ k.s1 == k.s1 ++ goal.A && g.B ++ k.s2 == k.s2 ++ goal.B &&
    g.low ++ k.s1 == goal.low &&
    (g.mid.take k.s1.length == k.s1) && (g.mid.drop k.s1.length ++ k.s2 == goal.mid) &&
    (g.high.take k.s2.length == k.s2) && (put (g.high.drop k.s2.length) 0 == put goal.high 0)

theorem Cert.round {k : Cert} (h : k.ok = true) (j t : Nat) :
    run k.code (k.base.at (k.X0 + j) (t + k.Y0)) k.p = k.base.at (k.X1 + j) (t + k.Y1) := by
  unfold Cert.ok at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hf, h⟩ := h
  split at h
  · cases h
  · rename_i g hg
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨cA, cB⟩, lo⟩, m1⟩, m2⟩, h1⟩, h2⟩ := h
    have e0 : k.base.at (k.X0 + j) (t + k.Y0) = (pad k.base k.x0 k.u0 k.v0 k.y0).at j t := by
      rw [pad_at]; unfold Cert.X0 Cert.Y0; congr 1 <;> omega
    have e1 : k.base.at (k.X1 + j) (t + k.Y1) = (pad k.base k.x1 k.u1 k.v1 k.y1).at j t := by
      rw [pad_at]; unfold Cert.X1 Cert.Y1; congr 1 <;> omega
    rw [e0, images_sound hf k.p hg, e1]
    have em : g.mid = k.s1 ++ g.mid.drop k.s1.length := by
      have := (List.take_append_drop k.s1.length g.mid).symm
      rw [m1] at this; exact this
    have eh : g.high = k.s2 ++ g.high.drop k.s2.length := by
      have := (List.take_append_drop k.s2.length g.high).symm
      rw [h1] at this; exact this
    unfold Family.at
    rw [em, eh, put_append, put_append, conj cB, h2, conj cA, ← put_append, lo,
      ← put_append, m2]

/-- `A` is the fuel: each round uses `X0 - X1` copies of it and adds `Y1 - Y0` copies of `B`. -/
theorem Cert.roundsA {k : Cert} (h : k.ok = true) (hx : k.X1 ≤ k.X0) (hy : k.Y0 ≤ k.Y1)
    (n j t : Nat) :
    run k.code (k.base.at (k.X1 + n * (k.X0 - k.X1) + j) (t + k.Y0)) (n * k.p) =
      k.base.at (k.X1 + j) (t + k.Y0 + n * (k.Y1 - k.Y0)) := by
  induction n generalizing j t with
  | zero => simp [run]
  | succ n ih =>
    have ep : (n+1) * k.p = k.p + n * k.p := by rw [Nat.succ_mul]; omega
    have e1 : k.X1 + (n+1) * (k.X0 - k.X1) + j = k.X0 + (n * (k.X0 - k.X1) + j) := by
      rw [Nat.succ_mul]; omega
    rw [ep, run_add, e1, Cert.round h]
    have e2 : k.X1 + (n * (k.X0 - k.X1) + j) = k.X1 + n * (k.X0 - k.X1) + j := by omega
    have e3 : t + k.Y1 = (t + (k.Y1 - k.Y0)) + k.Y0 := by omega
    rw [e2, e3, ih]
    congr 1
    rw [Nat.succ_mul]; omega

/-- `B` is the fuel. -/
theorem Cert.roundsB {k : Cert} (h : k.ok = true) (hx : k.X0 ≤ k.X1) (hy : k.Y1 ≤ k.Y0)
    (n j t : Nat) :
    run k.code (k.base.at (k.X0 + j) (t + k.Y1 + n * (k.Y0 - k.Y1))) (n * k.p) =
      k.base.at (k.X0 + n * (k.X1 - k.X0) + j) (t + k.Y1) := by
  induction n generalizing j t with
  | zero => simp [run]
  | succ n ih =>
    have ep : (n+1) * k.p = k.p + n * k.p := by rw [Nat.succ_mul]; omega
    have e1 : t + k.Y1 + (n+1) * (k.Y0 - k.Y1) = (t + n * (k.Y0 - k.Y1)) + k.Y0 := by
      rw [Nat.succ_mul]; omega
    rw [ep, run_add, e1, Cert.round h]
    have e2 : k.X1 + j = k.X0 + ((k.X1 - k.X0) + j) := by omega
    have e3 : t + n * (k.Y0 - k.Y1) + k.Y1 = t + k.Y1 + n * (k.Y0 - k.Y1) := by omega
    rw [e2, e3, ih]
    congr 1
    rw [Nat.succ_mul]; omega

/-- The width of a family member, minus one. -/
def Family.wd (f : Family) (j t : Nat) : Nat :=
  Nat.log2 (put f.high 0) + t * f.B.length + f.mid.length + j * f.A.length + f.low.length

theorem at_bounds (f : Family) (hz : 0 < put f.high 0) (j t : Nat) :
    2 ^ f.wd j t ≤ f.at j t ∧ f.at j t < 2 ^ (f.wd j t + 1) := by
  have lo : 2 ^ Nat.log2 (put f.high 0) ≤ put f.high 0 := Nat.log2_self_le (by omega)
  have hi : put f.high 0 < 2 ^ (Nat.log2 (put f.high 0) + 1) := Nat.lt_log2_self
  have u := put_upper f.low (copies_upper f.A j (put_upper f.mid (copies_upper f.B t hi)))
  have e : Nat.log2 (put f.high 0) + 1 + t * f.B.length + f.mid.length + j * f.A.length +
      f.low.length = f.wd j t + 1 := by unfold Family.wd; omega
  rw [e] at u
  exact ⟨put_lower _ (copies_lower _ j (put_lower _ (copies_lower _ t lo))), u⟩

/-- With `A` as fuel: the start with `n` rounds of fuel is below `2 ^ (wd + 1)`, and
after `n` rounds the value is at least `2 ^ wd` of the family with `n` rounds of growth. -/
theorem Cert.climbA {k : Cert} (h : k.ok = true) (hx : k.X1 ≤ k.X0) (hy : k.Y0 ≤ k.Y1)
    (hz : 0 < put k.base.high 0) (n : Nat) :
    k.base.at (k.X1 + n * (k.X0 - k.X1)) k.Y0 < 2 ^ (k.base.wd (k.X1 + n * (k.X0 - k.X1)) k.Y0 + 1) ∧
    2 ^ k.base.wd k.X1 (k.Y0 + n * (k.Y1 - k.Y0)) ≤
      run k.code (k.base.at (k.X1 + n * (k.X0 - k.X1)) k.Y0) (n * k.p) := by
  have r := Cert.roundsA h hx hy n 0 0
  simp only [Nat.add_zero, Nat.zero_add] at r
  rw [r]
  exact ⟨(at_bounds _ hz _ _).2, (at_bounds _ hz _ _).1⟩

/-- With `B` as fuel. -/
theorem Cert.climbB {k : Cert} (h : k.ok = true) (hx : k.X0 ≤ k.X1) (hy : k.Y1 ≤ k.Y0)
    (hz : 0 < put k.base.high 0) (n : Nat) :
    k.base.at k.X0 (k.Y1 + n * (k.Y0 - k.Y1)) < 2 ^ (k.base.wd k.X0 (k.Y1 + n * (k.Y0 - k.Y1)) + 1) ∧
    2 ^ k.base.wd (k.X0 + n * (k.X1 - k.X0)) k.Y1 ≤
      run k.code (k.base.at k.X0 (k.Y1 + n * (k.Y0 - k.Y1))) (n * k.p) := by
  have r := Cert.roundsB h hx hy n 0 0
  simp only [Nat.add_zero, Nat.zero_add] at r
  rw [r]
  exact ⟨(at_bounds _ hz _ _).2, (at_bounds _ hz _ _).1⟩

/-- Wires gained per round: one block is the fuel, and the other gains more than it loses. -/
def Cert.gainA (k : Cert) : Bool :=
  decide (0 < put k.base.high 0) && decide (k.X1 ≤ k.X0) && decide (k.Y0 ≤ k.Y1) &&
    decide ((k.X0 - k.X1) * k.base.A.length < (k.Y1 - k.Y0) * k.base.B.length)

def Cert.gainB (k : Cert) : Bool :=
  decide (0 < put k.base.high 0) && decide (k.X0 ≤ k.X1) && decide (k.Y1 ≤ k.Y0) &&
    decide ((k.Y0 - k.Y1) * k.base.B.length < (k.X1 - k.X0) * k.base.A.length)

/-- A start `x` of width at most `w + 1` whose orbit reaches width at least `w + n * g + 1`
after `n` rounds, for every `n`, where `g > 0` wires are gained per round and the
start is `n * f` wires wider than a fixed size. -/
def Climbs (c p f g : Nat) : Prop :=
  0 < g ∧ ∃ w0 : Nat, ∀ n : Nat, ∃ x : Nat,
    x < 2 ^ (w0 + n * f + 1) ∧ 2 ^ (w0 + n * (f + g)) ≤ run c x (n * p)

theorem Cert.climbs_A {k : Cert} (h : k.ok = true) (g : k.gainA = true) :
    Climbs k.code k.p ((k.X0 - k.X1) * k.base.A.length)
      ((k.Y1 - k.Y0) * k.base.B.length - (k.X0 - k.X1) * k.base.A.length) := by
  simp only [Cert.gainA, Bool.and_eq_true, decide_eq_true_eq] at g
  obtain ⟨⟨⟨hz, hx⟩, hy⟩, hg⟩ := g
  refine ⟨by omega, k.base.wd k.X1 k.Y0, fun n =>
    ⟨k.base.at (k.X1 + n * (k.X0 - k.X1)) k.Y0, ?_⟩⟩
  have c := Cert.climbA h hx hy hz n
  have ea : k.base.wd (k.X1 + n * (k.X0 - k.X1)) k.Y0 =
      k.base.wd k.X1 k.Y0 + n * ((k.X0 - k.X1) * k.base.A.length) := by
    unfold Family.wd; rw [Nat.add_mul, Nat.mul_assoc]; omega
  have eb : k.base.wd k.X1 (k.Y0 + n * (k.Y1 - k.Y0)) =
      k.base.wd k.X1 k.Y0 + n * ((k.X0 - k.X1) * k.base.A.length +
        ((k.Y1 - k.Y0) * k.base.B.length - (k.X0 - k.X1) * k.base.A.length)) := by
    have : (k.X0 - k.X1) * k.base.A.length +
        ((k.Y1 - k.Y0) * k.base.B.length - (k.X0 - k.X1) * k.base.A.length) =
        (k.Y1 - k.Y0) * k.base.B.length := by omega
    rw [this]; unfold Family.wd; rw [Nat.add_mul, Nat.mul_assoc]; omega
  rw [ea, eb] at c
  exact c

theorem Cert.climbs_B {k : Cert} (h : k.ok = true) (g : k.gainB = true) :
    Climbs k.code k.p ((k.Y0 - k.Y1) * k.base.B.length)
      ((k.X1 - k.X0) * k.base.A.length - (k.Y0 - k.Y1) * k.base.B.length) := by
  simp only [Cert.gainB, Bool.and_eq_true, decide_eq_true_eq] at g
  obtain ⟨⟨⟨hz, hx⟩, hy⟩, hg⟩ := g
  refine ⟨by omega, k.base.wd k.X0 k.Y1, fun n =>
    ⟨k.base.at k.X0 (k.Y1 + n * (k.Y0 - k.Y1)), ?_⟩⟩
  have c := Cert.climbB h hx hy hz n
  have ea : k.base.wd k.X0 (k.Y1 + n * (k.Y0 - k.Y1)) =
      k.base.wd k.X0 k.Y1 + n * ((k.Y0 - k.Y1) * k.base.B.length) := by
    unfold Family.wd; rw [Nat.add_mul, Nat.mul_assoc]; omega
  have eb : k.base.wd (k.X0 + n * (k.X1 - k.X0)) k.Y1 =
      k.base.wd k.X0 k.Y1 + n * ((k.Y0 - k.Y1) * k.base.B.length +
        ((k.X1 - k.X0) * k.base.A.length - (k.Y0 - k.Y1) * k.base.B.length)) := by
    have : (k.Y0 - k.Y1) * k.base.B.length +
        ((k.X1 - k.X0) * k.base.A.length - (k.Y0 - k.Y1) * k.base.B.length) =
        (k.X1 - k.X0) * k.base.A.length := by omega
    rw [this]; unfold Family.wd; rw [Nat.add_mul, Nat.mul_assoc]; omega
  rw [ea, eb] at c
  exact c

end SmallMachineClimb
