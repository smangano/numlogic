import SmallMachine40554Entry
import SmallMachine40554Return

/-! # Every orbit of 40554 repeats

A conserved quantity at a sequence of visits suffices. A nonrepeating
orbit eventually leaves every finite set, so we only need bounded words
at arbitrarily late times. Nothing is assumed about intervening ticks.
-/

namespace SmallMachine40554
open SmallMachineSlow SmallMachineBound SmallMachine13820
open SmallMachinePump (run_add)

private theorem mono_ones (n : Nat) {x y : Nat} (h : x ≤ y) :
    ones n x ≤ ones n y := by
  induction n with
  | zero => exact h
  | succ n ih => simp only [ones]; omega

/-- Fill in the missing bit, then extend to a common all-ones bound. -/
theorem word_bound (a c : Nat) : W a c ≤ M (potential a c + 1) := by
  have le : a+(c+1) ≤ potential a c + 1 := by unfold potential; omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le le
  rw [hk, M, ones_add (a+(c+1)), ones_add a]
  have fill : 2 * M c ≤ ones (c+1) 0 := by
    rw [ones, M]; omega
  exact mono_ones a (Nat.le_trans fill (mono_ones (c+1) (Nat.zero_le _)))

/-- For every time threshold there is a visit with the original potential
at or after that threshold, at most six ticks later. -/
theorem visits {a c : Nat} (ha : a%2 = 0) (hc : c%2 = 1) (n : Nat) :
    ∃ t b d, n ≤ t ∧ t ≤ n+6 ∧ b%2 = 0 ∧ d%2 = 1 ∧
      run 40554 (W a c) t = W b d ∧ potential b d = potential a c := by
  induction n with
  | zero => exact ⟨0,a,c,by decide,by decide,ha,hc,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨t,b,d,lo,hi,hb,hd,e,p⟩ := ih
    by_cases later : n < t
    · exact ⟨t,b,d,later,by omega,hb,hd,e,p⟩
    obtain ⟨u,f,g,pos,short,hf,hg,step,q⟩ := jump hb hd
    exact ⟨t+u,f,g,by omega,by omega,hf,hg,by rw [run_add,e,step],q.trans p⟩

theorem cycles : Cycles 40554 := by
  refine ⟨rows.1, fun x => ?_⟩
  obtain ⟨s,h⟩ := normalize x
  rcases h with zero | ⟨a,c,ha,hc,entry⟩
  · exact ⟨s,s+1,by omega,by rw [run,zero,tick_zero]⟩
  apply Classical.byContradiction
  intro missing
  have nr : NoRepeat 40554 x := fun i j lt eq => missing ⟨i,j,lt,eq⟩
  obtain ⟨n,hn⟩ := nr.escapes (M (potential a c + 1))
  obtain ⟨t,b,d,lo,_,_,_,e,p⟩ := visits ha hc n
  have outside := hn (s+t) (by omega)
  rw [run_add,entry,e,← p] at outside
  exact Nat.not_lt.mpr (word_bound b d) outside

end SmallMachine40554
