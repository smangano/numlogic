-- Generated after proposal selection. No scanner-specific module is imported.
import D222cCheck

open D222c SmallMachineSlow SmallMachineBound
namespace D222cLearned14247_14

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def tests : List (Option Nat) := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0]
noncomputable def tables : List Trie := columnTries 14247 14
noncomputable def tree (i : Nat) : Trie := tables[i]?.getD .empty

theorem flushes : Flushes 14247 := by decide +kernel

theorem step (x n : Nat) (hn : tests.length ≤ n) (pre : Holds 14247 x n tests) :
    Holds 14247 (tick 14247 x) n tests :=
  preserve flushes tests rfl tree rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) x n hn pre

theorem slide (x n : Nat) (hn : 14 ≤ n)
    (pre : ∀ i < 14, run 14247 x i < 2^n) : run 14247 x 14 < 2^n := by
  have post := step x n hn ((consecutive 14247 x n 14).mpr pre)
  have last := post 13 0 rfl
  rw [show run 14247 (tick 14247 x) 13 = run 14247 x 14 by
      rw [show 14 = 1 + 13 by decide, SmallMachinePump.run_add]; rfl] at last
  exact last

theorem ceiling (x : Nat) : ∃ b, ∀ t, run 14247 x t ≤ b :=
  D222c.ceiling (a := tests) rfl step x

theorem cycles : Cycles 14247 := D222c.cycles (a := tests) flushes rfl step

end D222cLearned14247_14
