import SmallMachineDiagonal

/-!
# Local certificate for two consecutive diagonal levels

The verifier reads an untrimmed level. Until a nonquiet cell arrives,
each history stays at zero and the corresponding side pays nothing.
The two bits crossing a cut are precisely the incoming bits of the two
sweeps. They suffice to reconstruct the output, including its last cell.

A table row stores these bits, the histories of the two words and a
credit bounding the accumulated output price minus input price. For
every permitted input cell the checker verifies a successor witness.
An end check is required even at the initial vertex.
-/
namespace SmallMachineDiagonal
open SmallMachineSlow

/-- Histories are base-eight digits. Zero denotes left padding,
digits 1 to 6 are the six cells. The last two digits test a triple. -/
def skip (q : Cell) (h : Nat) (y : Cell) : Bool := h % 64 == 0 && y == q

def push (span : Nat) (q : Cell) (h : Nat) (y : Cell) : Nat :=
  if skip q h y then 0 else (h % span)*8 + (y.val+1)

/-- Mask zero accepts every word, including the empty word. -/
def allows (mask : Nat) (q : Cell) (h : Nat) (y : Cell) : Bool :=
  mask == 0 || skip q h y || ((mask >>> ((h % 64)*8 + (y.val+1))) % 2 == 1)

def language (mask : Nat) (q : Cell) (h : Nat) : List Cell → Prop
  | [] => True
  | y :: ys => allows mask q h y = true ∧ language mask q (push 8 q h y) ys

/-- The state needed to continue a pair of sweeps at a cut. -/
structure Cut where
  h : Nat
  k : Nat
  b : Bit
  d : Bit
  deriving DecidableEq

def Cut.first (v : Cut) (c : Nat) (y : Cell) := SmallMachineDiagonal.mk (st c y) v.b
def Cut.second (v : Cut) (c : Nat) (y : Cell) := SmallMachineDiagonal.mk (st c (v.first c y)) v.d

/-- Odd levels start a fresh scanner in the first sweep, even ones
in the second. In both cases there is exactly one final cell. -/
def Cut.last (v : Cut) (c : Nat) (p : Bool) :=
  if p then SmallMachineDiagonal.mk (st c (SmallMachineDiagonal.mk 0 v.b)) v.d else SmallMachineDiagonal.mk 0 v.d

/-- At entry we need just two digits of history (span 8) and no prices.
The final graph retains four digits (span 512). Weights are in integer
units after clearing denominators. End charges sum the four right windows. -/
structure Cert where
  c : Nat
  p : Bool
  q : Cell
  span : Nat
  src : Nat
  dst : Nat
  scale : Nat
  weight : Nat → Nat
  ending : Nat → Nat
  size : Nat
  row : Nat → Nat
  link : Nat → Nat

namespace Cert
variable (C : Cert)

/-- Each row packs two 12-bit histories and two carry bits. -/
def cut (i : Nat) : Cut :=
  let a := C.row i
  ⟨a % 4096, (a >>> 12) % 4096, low (a >>> 24), low (a >>> 25)⟩

def credit (i : Nat) : Int := ((C.row i >>> 26 : Nat) : Int) - 100000

def dest (i : Nat) (y : Cell) : Nat := (C.link i >>> (12*y.val)) % 4096

def move (v : Cut) (y : Cell) : Cut :=
  ⟨push C.span C.q v.h y, push C.span C.q v.k (v.second C.c y),
    emit C.c y, emit C.c (v.first C.c y)⟩

/-- Nonempty cell payments include one unit of length. The stored
window and end weights have offsets 64 and 256 in unscaled units. -/
def pay (h : Nat) (y : Cell) : Int :=
  if skip C.q h y then 0 else
    (C.scale : Int) + C.weight (h*8+y.val+1) - (64*C.scale : Nat)

def finish (h : Nat) : Int := (C.ending h : Int) - (256*C.scale : Nat)

def price (h : Nat) : List Cell → Int
  | [] => C.finish h
  | y :: ys => C.pay h y + price (push C.span C.q h y) ys

/-- Reserve for up to four left and four right boundary weights.
An interior step cannot spend any of this reserve. -/
def reserve (h : Nat) : Int :=
  ((if h == 0 then 8 else if h < 8 then 7 else if h < 64 then 6
    else if h < 512 then 5 else 4) * C.scale * 64 : Nat)

def units (h : Nat) (y : Cell) : Int := if skip C.q h y then 0 else C.scale

def edge (i : Nat) (y : Cell) : Bool :=
  let v := C.cut i
  if allows C.src C.q v.h y then
    let z := v.second C.c y
    let j := C.dest i y
    allows C.dst C.q v.k z && decide (j < C.size) &&
    decide (C.cut j = C.move v y) &&
    decide (C.credit i + C.pay v.k z ≤ C.credit j + C.pay v.h y) &&
    decide (C.units v.h y + C.reserve (push C.span C.q v.h y) ≤ C.reserve v.h + C.pay v.h y)
  else true

def stop (i : Nat) : Bool :=
  let v := C.cut i
  let z := v.last C.c C.p
  allows C.dst C.q v.k z &&
  decide (C.credit i + C.pay v.k z + C.finish (push C.span C.q v.k z) ≤ C.finish v.h) &&
  decide (0 ≤ C.reserve v.h + C.finish v.h)

def check (i : Nat) : Bool :=
  C.stop i && C.edge i 0 && C.edge i 1 && C.edge i 2 &&
    C.edge i 3 && C.edge i 4 && C.edge i 5

structure Valid : Prop where
  span : C.span = 8 ∨ C.span = 512
  size : 0 < C.size
  cut : C.cut 0 = ⟨0,0,0,0⟩
  credit : C.credit 0 = 0
  rows : ∀ i, i < C.size → C.check i = true

def block (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => C.check (start+n) && block start n

theorem extend (m n : Nat) (prev : ∀ i, i < m → C.check i = true)
    (ok : C.block m n = true) : ∀ i, i < m+n → C.check i = true := by
  induction n with
  | zero => exact prev
  | succ n ih =>
    rw [block, Bool.and_eq_true] at ok
    intro i hi
    by_cases eq : i = m+n
    · exact eq.symm ▸ ok.1
    · exact ih ok.2 i (by omega)

end Cert
end SmallMachineDiagonal
