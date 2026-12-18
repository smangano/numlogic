import SmallMachineRankScan
import SmallMachineRankValues

/-!
# A synchronous comparator for the U rank

The semantic key uses natural positions. Only signs of comparisons
are retained in the automaton. A lit wire starts a new run if it changes
the parity of the most recent lit wire. Adjacent physical wires form
one packed digit. Positions use one-based physical time, so zero means
that an event has not yet occurred. One extra dark wire flushes a final
incomplete pair.
-/

namespace SmallMachineRank.Compare
open SmallMachineRegular

structure Flags where
  odd : Bool         -- current wire parity
  first : Bool       -- first pair
  prev : Bool        -- previous wire
  evenLit : Bool
  oddLit : Bool
  last : Bool        -- parity of most recent lit wire
  armed : Bool       -- first pair lit, still waiting for next lit pair
  deriving DecidableEq, Repr

def blank : Flags := ⟨false,true,false,false,false,false,false⟩

def mixed (s : Flags) := s.evenLit && s.oddLit
def change (s : Flags) (b : Bool) := b && (s.last != s.odd)
def occupied (s : Flags) (b : Bool) := s.odd && (s.prev || b)
def second (s : Flags) (b : Bool) := s.armed && occupied s b

def advance (s : Flags) (b : Bool) : Flags :=
  ⟨!s.odd, s.first && !s.odd, b, s.evenLit || (!s.odd && b),
    s.oddLit || (s.odd && b), if b then s.odd else s.last,
    if s.odd then (if s.first then s.prev || b else s.armed && !(s.prev || b))
    else s.armed⟩

/-- A single-word specification, allowed to remember positions. -/
structure Log where
  flags : Flags
  marker : Nat
  extent : Nat
  nextLit : Nat

def write (u : Log) (b : Bool) (time : Nat) : Log :=
  ⟨advance u.flags b, if change u.flags b then time else u.marker,
   if occupied u.flags b then time else u.extent,
   if second u.flags b then time else u.nextLit⟩

def history (x : Nat) : Nat → Log
  | 0 => ⟨blank,0,0,0⟩
  | n+1 => write (history x n) (x.testBit n) (n+1)

def key (u : Log) : Key :=
  ⟨mixed u.flags, u.marker, u.extent, u.nextLit, u.flags.last⟩

def close (x n : Nat) : Key := key (write (history x n) false (n+1))
def rankKey (x : Nat) : Key := close x (width x)
def order : Rel := fun x y => Better (rankKey x) (rankKey y)

structure Valid (u : Log) (n : Nat) : Prop where
  mark : u.marker ≤ n
  top : u.extent ≤ n
  inner : u.nextLit ≤ u.extent

theorem valid_write {u : Log} {n : Nat} (h : Valid u n) (b : Bool) :
    Valid (write u b (n+1)) (n+1) := by
  obtain ⟨p,w,i⟩ := h
  constructor
  · simp only [write]; split <;> omega
  · simp only [write]; split <;> omega
  · simp only [write,second]
    by_cases h : occupied u.flags b = true
    · simp [h]; split <;> omega
    simp [Bool.eq_false_iff.mpr h,i]

theorem valid (x n : Nat) : Valid (history x n) n := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih => exact valid_write ih _

theorem key_bound (x : Nat) : (rankKey x).nextLit ≤ (rankKey x).extent :=
  (valid_write (valid x (width x)) false).inner

private theorem flush (u : Log) (i j : Nat) :
    key (write (write u false i) false j) = key (write u false i) := by
  simp [key,write,mixed,advance,change,occupied,second]

theorem pad (x n : Nat) (hx : 0 < x) (hn : width x ≤ n) :
    close x n = rankKey x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => rfl
  | succ m ih =>
    let n := width x + m
    have pos := width_pos.mpr hx
    have dark := (SmallMachineU.top x (width x-1) (by omega)).2 n (by omega)
    change close x (n+1) = _
    change close x n = _ at ih
    rw [← ih,close,history,dark,flush]
    rfl

/-- The same three comparisons in finite control. -/
structure State where
  left : Flags
  right : Flags
  marker : Ordering
  extent : Ordering
  nextLit : Ordering
  deriving DecidableEq, Repr

def start : State := ⟨blank,blank,.eq,.eq,.eq⟩

def event (old : Ordering) (a b : Bool) : Ordering :=
  if a then (if b then .eq else .gt) else (if b then .lt else old)

def step (s : State) (a b : Bool) : State :=
  ⟨advance s.left a, advance s.right b,
   event s.marker (change s.left a) (change s.right b),
   event s.extent (occupied s.left a) (occupied s.right b),
   event s.nextLit (second s.left a) (second s.right b)⟩

def result (s : State) : Bool :=
  if mixed s.left then (!mixed s.right || s.marker == .gt)
  else !mixed s.right && (s.extent == .gt ||
    (s.extent == .eq && (s.nextLit == .gt ||
      (s.nextLit == .eq && s.left.last && !s.right.last))))

def accepts (s : State) : Prop := result (step s false false) = true

private def sign (a b : Nat) : Ordering :=
  if b < a then .gt else if b = a then .eq else .lt

private def project (u v : Log) : State :=
  ⟨u.flags, v.flags, sign u.marker v.marker, sign u.extent v.extent,
    sign u.nextLit v.nextLit⟩

private theorem update {n i j : Nat} (a b : Bool) (hi : i ≤ n) (hj : j ≤ n) :
    event (sign i j) a b = sign (if a then n+1 else i) (if b then n+1 else j) := by
  cases a <;> cases b
  · rfl
  · simp [event,sign,show ¬n+1<i by omega,show n+1≠i by omega]
  · simp [event,sign,show j<n+1 by omega]
  · simp [event,sign]

private theorem projection {n : Nat} {u v : Log} (hu : Valid u n) (hv : Valid v n)
    (a b : Bool) :
    step (project u v) a b = project (write u a (n+1)) (write v b (n+1)) := by
  simp only [project,step,write]
  rw [update _ _ hu.mark hv.mark,update _ _ hu.top hv.top,
      update _ _ (Nat.le_trans hu.inner hu.top) (Nat.le_trans hv.inner hv.top)]

private theorem track (x y n : Nat) :
    run step start x y n = project (history x n) (history y n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, ih, history, history, projection (valid _ _) (valid _ _)]

private theorem sign_gt (a b : Nat) : sign a b = .gt ↔ b < a := by
  unfold sign
  by_cases h : b < a
  · simp [h]
  by_cases e : b = a <;> simp [h,e]

private theorem sign_eq (a b : Nat) : sign a b = .eq ↔ b = a := by
  unfold sign
  by_cases h : b < a
  · simp [h,show b ≠ a by omega]
  by_cases e : b = a <;> simp [h,e]

private theorem finish (u v : Log) :
    result (project u v) = true ↔ Better (key u) (key v) := by
  by_cases h : mixed u.flags = true <;>
    simp [result, project, Better, key, h, sign_gt, sign_eq, and_assoc]

theorem compares {x y n : Nat} (hx : 0 < x) (hy : 0 < y)
    (nx : width x ≤ n) (ny : width y ≤ n) :
    accepts (run step start x y n) ↔ order x y := by
  rw [accepts,track,projection (valid x n) (valid y n),finish]
  change Better (close x n) (close y n) ↔ _
  rw [pad x n hx nx,pad y n hy ny]
  rfl

private theorem boundedFlags : Bounded Flags := by
  let b := Bounded.bool
  exact (b.prod (b.prod (b.prod (b.prod (b.prod (b.prod b)))))).of_inj
    (fun s : Flags => (s.odd,s.first,s.prev,s.evenLit,s.oddLit,s.last,s.armed))
    (by intro s t; cases s; cases t; simp)

theorem boundedState : Bounded State := by
  let o := Bounded.ordering
  exact (boundedFlags.prod (boundedFlags.prod (o.prod (o.prod o)))).of_inj
    (fun s : State => (s.left,s.right,s.marker,s.extent,s.nextLit))
    (by intro s t; cases s; cases t; simp)

theorem regular : Regular order :=
  regular_run step start accepts boundedState order
    (fun _ _ hx hy => compares hx hy (Nat.le_max_left _ _) (Nat.le_max_right _ _))

theorem blocks : TwoBlocks order := blocks_of_key rankKey key_bound

end SmallMachineRank.Compare
