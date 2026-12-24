import SmallMachine14247
import SmallMachineGrowth

/-!
# The deletion-free part of scanner 14247

In the notation of `notes/14247-rewriting.md`, start in C and keep the
first output. The four prefix rules preserve the length of each block.
An odd word settles its first five cells after at most five steps.
Once settled, these cells cycle independently of the entire suffix.
-/

namespace SmallMachine14247
open SmallMachineSlow

def G (x : Nat) := scan 14247 2 x

def iterG (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => G (iterG x n)

theorem iterG_add (x a b : Nat) : iterG x (a+b) = iterG (iterG x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, iterG, ih, iterG]

private theorem scan_even (q : State) (x : Nat) :
    scan 14247 q (2*x) = out 14247 q 0 + 2 * scan 14247 (next 14247 q 0) x := by
  rw [scan_step flushes, show low (2*x) = 0 from Fin.ext (by change 2*x%2 = 0; omega),
      show 2*x/2 = x by omega]

private theorem scan_odd (q : State) (x : Nat) :
    scan 14247 q (2*x+1) = out 14247 q 1 + 2 * scan 14247 (next 14247 q 1) x := by
  rw [scan_step flushes, show low (2*x+1) = 1 from Fin.ext (by change (2*x+1)%2 = 1; omega),
      show (2*x+1)/2 = x by omega]

theorem G_zero : G 0 = 0 := by rw [G, scan_zero]; rfl

theorem G_even (x : Nat) : G (2*x) = 2*G x := by
  rw [G, scan_even]
  change 0 + 2*G x = _
  omega

private theorem G_odd (x : Nat) : G (2*x+1) = 1 + 2 * scan 14247 0 x := by
  rw [G, scan_odd]
  rfl

private theorem A_odd (x : Nat) : scan 14247 0 (2*x+1) = 2*G x := by
  rw [scan_odd]
  change 0 + 2*G x = _
  omega

private theorem A_even (x : Nat) : scan 14247 0 (2*x) = 3 + 4*G (x/2) := by
  rw [scan_even]
  change 1 + 2 * scan 14247 1 x = _
  rw [scan_step flushes]
  have lo : low x = 0 ∨ low x = 1 := by
    have all : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
    exact all _
  rcases lo with h | h <;> rw [h] <;>
    change 1 + 2 * (1 + 2 * G (x/2)) = _ <;> omega

/-- Low-first 11 becomes 10. -/
theorem G_11 (x : Nat) : G (4*x+3) = 4*G x + 1 := by
  rw [show 4*x+3 = 2*(2*x+1)+1 by omega, G_odd, A_odd]
  omega

/-- Low-first 100 and 101 both become 111. -/
theorem G_10b (x : Nat) : G (4*x+1) = 8*G (x/2) + 7 := by
  rw [show 4*x+1 = 2*(2*x)+1 by omega, G_odd, A_even]
  omega

theorem G_odd_tick (x : Nat) : tick 14247 (2*x+1) = G x := by
  rw [tick, A_odd]
  omega

theorem G_tick_00 (x : Nat) : tick 14247 (4*x) = 2*G x + 1 := by
  rw [tick, show 4*x = 2*(2*x) by omega, A_even, show 2*x/2 = x by omega]
  omega

theorem G_tick_01 (x : Nat) : tick 14247 (4*x+2) = 2*G x + 1 := by
  rw [tick, show 4*x+2 = 2*(2*x+1) by omega, A_even, show (2*x+1)/2 = x by omega]
  omega

/-- The low-first words 11110, 10100, 11100 and 10111. -/
def Tile (r : Nat) : Prop := r = 15 ∨ r = 5 ∨ r = 7 ∨ r = 29

theorem tile_15 (y : Nat) : G (15 + 32*y) = 5 + 32*G y := by
  rw [show 15+32*y = 4*(4*(2*y)+3)+3 by omega, G_11, G_11, G_even]
  omega

theorem tile_5 (y : Nat) : G (5 + 32*y) = 7 + 32*G y := by
  rw [show 5+32*y = 4*(8*y+1)+1 by omega, G_10b,
      show (8*y+1)/2 = 2*(2*y) by omega, G_even, G_even]
  omega

theorem tile_7 (y : Nat) : G (7 + 32*y) = 29 + 32*G y := by
  rw [show 7+32*y = 4*(4*(2*y)+1)+3 by omega, G_11, G_10b,
      show 2*y/2 = y by omega]
  omega

theorem tile_29 (y : Nat) : G (29 + 32*y) = 15 + 32*G y := by
  rw [show 29+32*y = 4*(8*y+7)+1 by omega, G_10b,
      show (8*y+7)/2 = 4*y+3 by omega, G_11]
  omega

theorem extra (y : Nat) : G (23 + 32*y) = 29 + 32 * G y := by
  rw [show 23+32*y = 4*(4*(2*y+1)+1)+3 by omega, G_11, G_10b,
      show (2*y+1)/2 = y by omega]
  omega

theorem tile_step (r y : Nat) (hr : Tile r) : G (r + 32*y) = G r + 32 * G y := by
  have phases : G 15 = 5 ∧ G 5 = 7 ∧ G 7 = 29 ∧ G 29 = 15 := by decide +kernel
  obtain ⟨a,b,c,d⟩ := phases
  rcases hr with h | h | h | h <;> rw [h] <;>
    simp only [tile_15, tile_5, tile_7, tile_29, a, b, c, d]

theorem tile_next (r : Nat) (hr : Tile r) : Tile (G r) := by
  rcases hr with h | h | h | h <;> rw [h] <;> unfold Tile <;> decide +kernel

theorem tile_period (r y : Nat) (hr : Tile r) :
    iterG (r + 32*y) 4 = r + 32 * iterG y 4 := by
  rcases hr with h | h | h | h <;> rw [h] <;>
    simp only [iterG, tile_15, tile_5, tile_7, tile_29]

/-- The first five output bits are independent of all higher input bits. -/
theorem G_mod (x y : Nat) (h : x%32 = y%32) : G x%32 = G y%32 := by
  have first (z : Nat) : G z % 32 = (SmallMachineGrowth.split 14247 5 [2] (z%32)).2 := by
    obtain ⟨hb, eq⟩ := SmallMachineGrowth.split_eq flushes 5 [2] (z%32) (z/32) (by omega)
    rw [show 2^5 = 32 by decide] at hb eq
    rw [Nat.mod_add_div] at eq
    change G z = _ at eq
    omega
  rw [first x, first y, h]

theorem iterG_mod (x y t : Nat) (h : x%32 = y%32) :
    iterG x t%32 = iterG y t%32 := by
  induction t with
  | zero => exact h
  | succ t ih => exact G_mod _ _ ih

theorem ready (x : Nat) (hx : x%2 = 1) :
    Tile (iterG x 4 % 32) ∨ iterG x 4 % 32 = 23 := by
  have table : ∀ r : Fin 32, r.val%2=1 →
      Tile (iterG r.val 4 % 32) ∨ iterG r.val 4 % 32 = 23 := by
    unfold Tile
    decide +kernel
  rw [iterG_mod x (x%32) 4 (by omega)]
  exact table ⟨x%32, by omega⟩ (by change x%32%2 = 1; omega)

theorem settled (x : Nat) (hx : x%2 = 1) : Tile (iterG x 5 % 32) := by
  have t := ready x hx
  rw [iterG, G_mod _ (iterG x 4 % 32) (by omega)]
  rcases t with h|h
  · have u := tile_next _ h
    unfold Tile at *
    omega
  · rw [h]
    unfold Tile
    decide +kernel

end SmallMachine14247
