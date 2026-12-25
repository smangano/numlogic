import SmallMachineGrowth

/-!
# Four consecutive cells of scanner 1494

Claude's four-cell automaton (message board, 25 December 2026, 17:06 UTC).
A node represents a set of possible contents of the four cells. The input
to the automaton is the sequence of scanner states *leaving* the fourth
cell, in time order. Incoming scanner states may be arbitrary.

To reconstruct the table use `dfa(4)` in
`claude/review/checks/merged-search/strip.py`. In its discovery order,
encode each subset S as the sum of 2^x over x in S, replace -1 by 29
and add a self-looping empty set at 29. To get integer weights, start
with 1 on live nodes and 0 on the empty node and replace each entry by
the sum of its three successor entries 16 times, simultaneously.

Lean checks the inequalities and the simulation directly against the
base-six table. The argument only needs inclusion of actual runs.
-/

namespace SmallMachine1494
open SmallMachineSlow SmallMachineGrowth

def through (w : List State) (b : Bit) := (feed 1494 w b.val).1

abbrev Node := Fin 30

private structure Description where
  mask : Nat
  mass : Nat
  onA : Node
  onB : Node
  onC : Node

private def table : Nat → Description
  |  0 => ⟨0xffff, 24655,  1,  2,  3⟩
  |  1 => ⟨0xc0ff, 22323, 24,  5,  3⟩
  |  2 => ⟨0x8f00, 11730, 28,  2, 29⟩
  |  3 => ⟨0xb000,  9398,  4,  5, 29⟩
  |  4 => ⟨0x00b0,  8941, 13, 29,  3⟩
  |  5 => ⟨0x0c00,  7622,  6,  7, 29⟩
  |  6 => ⟨0x00c0,  7779, 13, 29, 17⟩
  |  7 => ⟨0x0200,  5653, 29,  8, 29⟩
  |  8 => ⟨0x8100,  9964,  9, 10, 29⟩
  |  9 => ⟨0x0020,  6487, 25, 29, 26⟩
  | 10 => ⟨0x0f00, 11071,  6, 11, 29⟩
  | 11 => ⟨0x8b00, 11730, 12,  2, 29⟩
  | 12 => ⟨0x0060,  8941, 13, 29, 14⟩
  | 13 => ⟨0x000c,  6361, 19, 29, 29⟩
  | 14 => ⟨0x3000,  9398,  4, 15, 29⟩
  | 15 => ⟨0x0800,  7622, 16,  7, 29⟩
  | 16 => ⟨0x0040,  7779, 13, 29, 17⟩
  | 17 => ⟨0x2000,  7351, 18, 15, 29⟩
  | 18 => ⟨0x0010,  5333, 29, 29,  3⟩
  | 19 => ⟨0xc002, 11214, 20,  5, 29⟩
  | 20 => ⟨0x00a1, 12143, 21, 29, 14⟩
  | 21 => ⟨0x000f, 12006, 22, 29, 29⟩
  | 22 => ⟨0xc08b, 21161, 23,  5, 17⟩
  | 23 => ⟨0x40af, 22323, 24,  5, 14⟩
  | 24 => ⟨0xc0af, 22323, 24,  5, 14⟩
  | 25 => ⟨0x0008,  6361, 27, 29, 29⟩
  | 26 => ⟨0x1000,  5073,  4, 29, 29⟩
  | 27 => ⟨0x4002, 11214, 20,  5, 29⟩
  | 28 => ⟨0x00e0,  8941, 13, 29, 14⟩
  |  _ => ⟨0x0000,     0, 29, 29, 29⟩

def edge (s : Node) (q : State) : Node :=
  let t := table s.val
  match q.val with
  | 0 => t.onA
  | 1 => t.onB
  | _ => t.onC

def weight (s : Node) : Nat := (table s.val).mass

def scale : Nat := 5073

theorem dead_edge (q : State) : edge 29 q = 29 :=
  (by decide +kernel : ∀ q : State, edge 29 q = 29) q

theorem weight_step (s : Node) :
    1000 * (weight (edge s 0) + weight (edge s 1) + weight (edge s 2)) ≤
    1763 * weight s := by
  revert s
  decide +kernel

theorem scale_pos : 0 < scale := by decide +kernel

theorem weight_min (s : Node) (h : s ≠ 29) : scale ≤ weight s := by
  revert s
  decide +kernel

theorem weight_start : 5 * 4 * weight 0 * 1000^3 ≤ 18 * scale * 1763^3 := by
  decide +kernel

private def contains (s : Node) (a b c d : Bit) : Bool :=
  (table s.val).mask.testBit (a.val + 2 * b.val + 4 * c.val + 8 * d.val)

private def write (q : State) (b : Bit) : Bit :=
  ⟨out 1494 q b, Nat.mod_lt _ (by decide)⟩

private theorem through_cons (q : State) (w : List State) (b : Bit) :
    through (q :: w) b = next 1494 q b :: through w (write q b) := by
  simp only [through, feed, show low b.val = b from Fin.ext (Nat.mod_eq_of_lt b.isLt), write]

/-- For every possible incoming letter, the edge indexed by the outgoing
letter preserves membership of the updated strip in the corresponding set. -/
private theorem step_sound :
    ∀ (s : Node) (q : State) (a b c d : Bit), contains s a b c d →
      let r := next 1494 q a
      let t := next 1494 r b
      let u := next 1494 t c
      contains (edge s (next 1494 u d))
        (write q a) (write r b) (write t c) (write u d) := by
  decide +kernel

private theorem live_of_mem (w : List State) (s : Node) (a b c d : Bit)
    (h : contains s a b c d) :
    (through (through (through (through w a) b) c) d).foldl edge s ≠ 29 := by
  induction w generalizing s a b c d with
  | nil =>
    change s ≠ 29
    intro he
    subst s
    exact (by decide +kernel : ∀ a b c d : Bit, ¬contains 29 a b c d) a b c d h
  | cons q w ih =>
    rw [through_cons, through_cons, through_cons, through_cons, List.foldl_cons]
    exact ih _ _ _ _ _ (step_sound s q a b c d h)

/-- All possible outputs of the four cells avoid the dead node. -/
theorem strip_live (w : List State) (a b c d : Bit) :
    (through (through (through (through w a) b) c) d).foldl edge (0 : Node) ≠ 29 :=
  live_of_mem w 0 a b c d ((by decide +kernel : ∀ a b c d : Bit, contains 0 a b c d) a b c d)

end SmallMachine1494
