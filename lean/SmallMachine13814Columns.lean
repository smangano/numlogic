import SmallMachine13814Invariant

/-!
# Reading six simultaneous scans on 13814

Each coordinate is a phase of the orbit. One column holds one bit of
each phase. At a cut, s.q specifies the six scan states, and s.r the
six bits that must be emitted next. A scan still has to produce its
required bit followed by the rest of the next phase, including wraparound.
-/

namespace SmallMachine13814.Columns
open SmallMachineSlow

structure Six (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α
  f : α
  deriving DecidableEq, Repr

abbrev Row := Six Nat
abbrev Bits := Six Bit

def Six.rot {α} (x : Six α) : Six α := ⟨x.b,x.c,x.d,x.e,x.f,x.a⟩
def Six.map {α β} (g : α → β) (x : Six α) : Six β :=
  ⟨g x.a,g x.b,g x.c,g x.d,g x.e,g x.f⟩

def join (m : Nat) (v x : Row) : Row :=
  ⟨v.a + m*x.a, v.b + m*x.b, v.c + m*x.c, v.d + m*x.d,
   v.e + m*x.e, v.f + m*x.f⟩

def zero : Row := ⟨0,0,0,0,0,0⟩
def total (x : Row) := x.a+x.b+x.c+x.d+x.e+x.f

structure Cut where
  q : Six State
  r : Bits
  deriving DecidableEq, Repr

def Cut.rot (s : Cut) : Cut := ⟨s.q.rot, s.r.rot⟩

def Holds (s : Cut) (x : Row) : Prop :=
  scan 13814 s.q.a x.a = s.r.a.val + 2*x.b ∧
  scan 13814 s.q.b x.b = s.r.b.val + 2*x.c ∧
  scan 13814 s.q.c x.c = s.r.c.val + 2*x.d ∧
  scan 13814 s.q.d x.d = s.r.d.val + 2*x.e ∧
  scan 13814 s.q.e x.e = s.r.e.val + 2*x.f ∧
  scan 13814 s.q.f x.f = s.r.f.val + 2*x.a

theorem rotate (s : Cut) (x : Row) : Holds s.rot x.rot ↔ Holds s x := by
  simp only [Holds, Cut.rot, Six.rot]
  simp only [and_left_comm, and_comm]

def start : Cut := ⟨⟨0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0⟩⟩
def hub : Cut := ⟨⟨0,1,0,1,1,1⟩, ⟨0,1,0,1,1,1⟩⟩
def stop : Cut := ⟨⟨2,2,2,2,2,2⟩, ⟨0,0,0,0,0,0⟩⟩

private def wires (q : State) (r : Bit) : List Bit :=
  [0,1].filter fun b => out 13814 q b == r.val

private theorem wire_mem (q : State) (r b : Bit) :
    b ∈ wires q r ↔ out 13814 q b = r.val := by
  revert q r b
  decide +kernel

def options (s : Cut) : List Bits :=
  (wires s.q.a s.r.a).flatMap fun a =>
  (wires s.q.b s.r.b).flatMap fun b =>
  (wires s.q.c s.r.c).flatMap fun c =>
  (wires s.q.d s.r.d).flatMap fun d =>
  (wires s.q.e s.r.e).flatMap fun e =>
  (wires s.q.f s.r.f).map fun f => ⟨a,b,c,d,e,f⟩

def advance (s : Cut) (b : Bits) : Cut :=
  ⟨⟨next 13814 s.q.a b.a, next 13814 s.q.b b.b, next 13814 s.q.c b.c,
    next 13814 s.q.d b.d, next 13814 s.q.e b.e, next 13814 s.q.f b.f⟩, b.rot⟩

def prepend (b : Bits) (y : Row) : Row := join 2 (b.map Fin.val) y

private theorem one (q : State) (r b c : Bit) (x y : Nat) :
    scan 13814 q (b.val + 2*x) = r.val + 2*(c.val + 2*y) ↔
      out 13814 q b = r.val ∧ scan 13814 (next 13814 q b) x = c.val + 2*y := by
  rw [scan_step flushes,
    show low (b.val + 2*x) = b from Fin.ext (by change (b.val + 2*x)%2 = b.val; omega),
    show (b.val + 2*x)/2 = x by omega]
  have : out 13814 q b < 2 := Nat.mod_lt _ (by decide)
  omega

theorem column (s : Cut) (b : Bits) (y : Row) :
    Holds s (prepend b y) ↔ b ∈ options s ∧ Holds (advance s b) y := by
  cases b
  simp only [Holds, prepend, join, Six.map, one, advance, Six.rot,
        options, List.mem_flatMap, List.mem_map, Six.mk.injEq, wire_mem]
  constructor
  · rintro ⟨⟨a,A⟩,⟨b,B⟩,⟨c,C⟩,⟨d,D⟩,⟨e,E⟩,⟨f,F⟩⟩
    exact ⟨⟨_,a,_,b,_,c,_,d,_,e,_,f,rfl,rfl,rfl,rfl,rfl,rfl⟩,A,B,C,D,E,F⟩
  · rintro ⟨⟨_,a,_,b,_,c,_,d,_,e,_,f,rfl,rfl,rfl,rfl,rfl,rfl⟩,A,B,C,D,E,F⟩
    exact ⟨⟨a,A⟩,⟨b,B⟩,⟨c,C⟩,⟨d,D⟩,⟨e,E⟩,⟨f,F⟩⟩

theorem split (s : Cut) (x : Row) :
    Holds s x ↔ ∃ b ∈ options s, ∃ y, Holds (advance s b) y ∧ x = prepend b y := by
  constructor
  · intro h
    have eq : x = prepend (x.map low) (x.map (· / 2)) := by
      cases x
      simp [prepend, join, Six.map, low, Nat.mod_add_div]
    rw [eq, column] at h
    exact ⟨_, h.1, _, h.2, eq⟩
  · rintro ⟨b,hb,y,hy,rfl⟩
    exact (column ..).mpr ⟨hb,hy⟩

/-- This is only a necessary test. Every actual solution can always
supply another column, even when the remaining six values are zero. -/
def survives : Nat → Cut → Bool
  | 0, _ => true
  | n+1, s => (options s).any fun b => survives n (advance s b)

theorem survives_of_holds (n : Nat) (s : Cut) (x : Row) (h : Holds s x) :
    survives n s = true := by
  induction n generalizing s x with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,hb,y,hy,_⟩ := (split s x).mp h
    exact List.any_eq_true.mpr ⟨b,hb,ih _ y hy⟩

/-- Five additional columns prune dead ends. The exact remaining
equations at the cut are retained, so no sufficiency assumption is needed. -/
def blocks : Nat → Cut → List (Row × Cut)
  | 0, s => if survives 5 s then [(zero,s)] else []
  | n+1, s => (options s).flatMap fun b =>
      (blocks n (advance s b)).map fun p => (prepend b p.1,p.2)

def Extends (m : Nat) (x : Row) (p : Row × Cut) : Prop :=
  ∃ y, Holds p.2 y ∧ x = join m p.1 y

private theorem combine (b : Bits) (n : Nat) (x y : Row) :
    prepend b (join (2^n) x y) = join (2^(n+1)) (prepend b x) y := by
  simp only [prepend, join, Nat.pow_succ', Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem peel (n : Nat) (s : Cut) (x : Row) :
    Holds s x ↔ ∃ p ∈ blocks n s, Extends (2^n) x p := by
  induction n generalizing s x with
  | zero =>
    have base (y : Row) : join 1 zero y = y := by simp [join, zero]
    constructor
    · intro h
      exact ⟨(zero,s),by simp [blocks, survives_of_holds 5 s x h],x,h,(base x).symm⟩
    · rintro ⟨p,hp,y,hy,rfl⟩
      have : p = (zero,s) := by
        rw [blocks] at hp
        split at hp <;> simp_all
      subst p
      change Holds s (join 1 zero y)
      rwa [base]
  | succ n ih =>
    simp only [blocks, List.mem_flatMap, List.mem_map]
    constructor
    · intro h
      obtain ⟨b,hb,y,hy,rfl⟩ := (split s x).mp h
      obtain ⟨⟨v,t⟩,hp,z,hz,rfl⟩ := (ih _ _).mp hy
      exact ⟨_,⟨b,hb,_,hp,rfl⟩,z,hz,combine b n v z⟩
    · rintro ⟨_,⟨b,hb,⟨v,t⟩,hp,rfl⟩,z,hz,rfl⟩
      apply (split ..).mpr
      exact ⟨b,hb,_,(ih _ _).mpr ⟨_,hp,z,hz,rfl⟩,(combine b n v z).symm⟩

end SmallMachine13814.Columns
