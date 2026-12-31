-- Generated after proposal selection. No scanner-specific module is imported.
import D222cDirect

open D222c SmallMachineSlow SmallMachineBound
namespace D222cReturn14247_18

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def tests : List (Option Nat) := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0]
noncomputable def tables : List Trie := directTries 14247 18
noncomputable def tree (i : Nat) : Trie := tables[i]?.getD .empty

theorem flushes : Flushes 14247 := by decide +kernel

theorem back (x n : Nat) (hn : 18 ≤ n) (hx : x < 2^n) :
    run 14247 x 18 < 2^n :=
  direct flushes 18 (by decide) tree rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) x n hn hx

theorem step (x n : Nat) (hn : tests.length ≤ n) (pre : Holds 14247 x n tests) :
    Holds 14247 (tick 14247 x) n tests :=
  by_return back x n hn pre

theorem ceiling (x : Nat) : ∃ b, ∀ t, run 14247 x t ≤ b :=
  D222c.ceiling (a := tests) rfl step x

theorem cycles : Cycles 14247 := D222c.cycles (a := tests) flushes rfl step

end D222cReturn14247_18
