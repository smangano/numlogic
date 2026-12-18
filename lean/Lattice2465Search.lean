import Lattice2465Base

/-! Executable search for a witness to ABN Open Problem 1.
A result of true certifies exclusion. The fuel-zero case fails closed. -/
namespace Lattice2465

structure Row where
  v : Nat
  bits : Nat
  saved : Nat

def cover : List Row → Nat
  | [] => 0
  | r :: rs => r.bits ||| cover rs

/-- Remember the value at time 100, before applying step 101. -/
def remember (t : Nat) (r : Row) : Nat := if t = 100 then r.v else r.saved

def up (t : Nat) (r : Row) : Row :=
  ⟨(3*r.v+1)/2, r.bits*2 + r.v%2, remember t r⟩

def down (t : Nat) (r : Row) : Row :=
  ⟨r.v/2, r.bits, remember t r⟩

def halves (t : Nat) (rs : List Row) : List Row :=
  (rs.filter (fun r => r.v % 2 == 0)).map (down t)

def covered (a : Nat) (rs : List Row) : Bool :=
  let want := 2^a - 1
  (cover rs &&& want) == want

/-- Test the H inequality with the common power of 2 cancelled. -/
def enough (base x t a : Nat) : Bool :=
  decide ((base <<< (65*a - 41*t)) ≤ (x^41 <<< (41*t - 65*a)))

/-- A repeat at distance 1 through 64 contradicts the reduced fraction. -/
def shortReturn (t : Nat) (rs : List Row) : Bool :=
  decide (100 < t ∧ t ≤ 164) && rs.all (fun r => r.v == r.saved)

/-- Each node tries every compatible branch. A false result, even at
one leaf, prevents certification of the starting maximum. -/
def check (base : Nat) : Nat → Nat → Nat → Nat → List Row → Bool
  | 0, _, _, _, _ => false
  | fuel+1, t, a, x, rs =>
    shortReturn t rs ||
    ((!(rs.any (fun r => r.v % 2 == 1)) ||
      let y := (3*x+1)/2
      !enough base y (t+1) (a+1) ||
      check base fuel (t+1) (a+1) y (rs.map (up t))) &&
     (t == 0 || x % 2 != 0 ||
      let es := halves t rs
      !covered a es || check base fuel (t+1) a (x/2) es))

def root (m : Nat) : Bool :=
  check (m^41) 2300 0 0 m ((List.range (m+1)).map (fun v => ⟨v,0,0⟩))

def sweep : Bool :=
  ((List.range 1192).map (fun m => Task.spawn (fun _ => root m))).all Task.get

end Lattice2465
