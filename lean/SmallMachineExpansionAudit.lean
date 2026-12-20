import SmallMachineFamilies

/-!
# Counterexamples to uniform growth on all 24 representatives

The test in SmallMachineGrowth.strict compares the numerical value at
time j with the value at a later time n, for every input at least 2^n.
For each j < n ≤ 8 the witnesses below violate that comparison, even
when the test is restricted to orbits staying at least 256 through tick 8.
This also refutes strict growth in width on the same domain.

Different comparisons can need different inputs. Nothing here excludes
an escaping orbit, a larger cutoff, or growth on an invariant subset.
-/

namespace SmallMachineExpansionAudit
open SmallMachineSlow SmallMachineRegular SmallMachineFamilies

/-- For each code, a small list of starts that together cover all 36
comparisons. These can be found by scanning 256 ≤ x < 8192, discarding
traces that drop below 256 through tick 8, then repeatedly choosing the
least start covering the most remaining comparisons. -/
def witnesses : List (Nat × List Nat) := [
  (315,[612,917]), (321,[682,853]), (1494,[4162,2626,556]),
  (9450,[5536,657]), (10134,[7681,435]), (13814,[5984,4517,3089]),
  (13815,[5149,2072,3456]), (13820,[4240,1555,258]), (14031,[4185,2592,577]),
  (14247,[7552,5124]), (14252,[6016,659]), (17169,[6148,1925]),
  (17262,[4610,853]), (23649,[511]), (25902,[1023]), (28350,[511]),
  (40338,[5192,4320,3106]), (40374,[5462,3456,2306]), (40554,[4382,2046]),
  (1611,[1484,861,281]), (11286,[3873,534]), (20358,[742,447,261]),
  (23643,[3881,533]), (28724,[3874,535])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked : witnesses.map Prod.fst = targets ∧
    ∀ r ∈ witnesses,
      (∀ x ∈ r.2, ∀ i ∈ List.range 9, 256 ≤ run r.1 x i) ∧
      ∀ n ∈ List.range 9, ∀ j ∈ List.range n, ∃ x ∈ r.2,
        run r.1 x n ≤ run r.1 x j := by
  decide +kernel

private theorem width_mono {x y : Nat} (h : x ≤ y) : width x ≤ width y := by
  induction y using Nat.strongRecOn generalizing x with
  | ind y ih =>
    by_cases z : x = 0
    · subst x; rw [width,if_pos rfl]; omega
    rw [width,if_neg z,width.eq_1 y,if_neg (by omega)]
    have := ih (y/2) (by omega) (x:=x/2) (by omega)
    omega

theorem counterexample {c j k : Nat} (hc : c ∈ targets) (hk : 0 < k) (ht : j+k ≤ 8) :
    ∃ x, (∀ i ≤ 8, 256 ≤ run c x i) ∧
      run c x (j+k) ≤ run c x j ∧ width (run c x (j+k)) ≤ width (run c x j) := by
  rw [← checked.1] at hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  obtain ⟨high,cover⟩ := checked.2 r hr
  obtain ⟨x,hx,h⟩ := cover (j+k) (List.mem_range.mpr (by omega)) j
    (List.mem_range.mpr (by omega))
  exact ⟨x,fun i hi => high x hx i (List.mem_range.mpr (by omega)),h,width_mono h⟩

/-- No size of credit table can certify uniform strict growth by this
method within the stated time budget. -/
theorem no_certificate {d : SmallMachineGrowth.Certificate}
    (hc : d.c ∈ targets) (ht : d.j+d.k ≤ 8) : ¬SmallMachineGrowth.Valid d := by
  rintro ⟨hf,hk,hcl,hco,_⟩
  obtain ⟨x,high,h,_⟩ := counterexample hc hk ht
  have hx : 2^(d.j+d.k) ≤ x :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ht) (high 0 (by decide))
  exact Nat.not_lt_of_ge h (SmallMachineGrowth.strict hf hcl hco x hx)

end SmallMachineExpansionAudit
