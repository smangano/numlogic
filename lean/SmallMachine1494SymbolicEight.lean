import SmallMachine1494SymbolicThreshold

/-!
# Eight total states are necessary for a regular symbolic certificate

Sharpen the padding loop argument using the forbidden factor 31.
In nine projected waits, cut 0 and two cuts from each of the three
groups 1–3, 4–6, 7–9 carry zero. With at most six live states some
pair repeats, so the padding can be shortened to at most eight waits.
The verified extinction at record level 44 then rules out this budget.
-/

namespace SmallMachine1494Symbolic.Recognizer
open SmallMachineSlow SmallMachine1494Lift

variable {m : Nat} (D : Recognizer m)

/-- Two consecutive projected zeros constrain three shared bits. A
carried one forces the next bit to be zero. The only remaining way to
have two ones is 101, which would require the child tags 31. -/
private theorem spaced : ∀ (a b : Tag) (t : Bit),
    projectTag a (parity b) = 0 → projectTag b t = 0 → ¬ (a = 3 ∧ b = 1) →
      (parity a = 0 ∧ parity b = 0) ∨ (parity a = 0 ∧ t = 0) ∨ (parity b = 0 ∧ t = 0) := by
  decide +kernel

/-- Among any three consecutive cuts in the projected padding, at
least two carry zero. The last cut may be exactly the end of padding. -/
private theorem two_zeros (c : Certificate D.accepts)
    {v w : List Tag} {r : Bit} {d : Nat} (hv : D.accepts v)
    (eq : project v r = List.replicate d 0 ++ w) (i : Nat) (le : i + 2 ≤ d) :
    ∃ j k : Nat, i ≤ j ∧ j < k ∧ k ≤ i + 2 ∧
      initial (v.drop j) r = 0 ∧ initial (v.drop k) r = 0 := by
  have suffix := (project_cut v r i).2
  have hi : i ≤ (List.replicate d (0 : Tag)).length := by simp; omega
  rw [eq, List.drop_append_of_le_length hi, List.drop_replicate,
      show d-i = (d-i-2) + 2 by omega, List.replicate_succ, List.replicate_succ,
      List.cons_append, List.cons_append] at suffix
  have ok : D.accepts (v.take i ++ v.drop i) := by rwa [List.take_append_drop]
  have next (n : Nat) : v.drop (i+n) = (v.drop i).drop n := List.drop_drop.symm
  cases tail : v.drop i with
  | nil => rw [tail, project] at suffix; contradiction
  | cons a u =>
    cases u with
    | nil => simp [tail, project] at suffix
    | cons b u =>
      rw [tail, project, project, List.cons.injEq, List.cons.injEq] at suffix
      rw [tail] at ok
      have forbidden : ¬ (a = 3 ∧ b = 1) := by
        rintro ⟨rfl, rfl⟩
        exact c.no31 _ _ ok
      have first : initial (v.drop i) r = parity a := by rw [tail]; rfl
      have second : initial (v.drop (i+1)) r = parity b := by rw [next, tail]; rfl
      have third : initial (v.drop (i+2)) r = initial u r := by rw [next, tail]; rfl
      rcases spaced a b (initial u r) suffix.1 suffix.2.1 forbidden with
        ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
      · exact ⟨i, i+1, by omega, by omega, by omega, first.trans p, second.trans q⟩
      · exact ⟨i, i+2, by omega, by omega, by omega, first.trans p, third.trans q⟩
      · exact ⟨i+1, i+2, by omega, by omega, by omega, second.trans p, third.trans q⟩

/-- Cut zero and two cuts from each disjoint triple give seven zeros.
At most six live states cannot distinguish them all. -/
theorem nine_loops (c : Certificate D.accepts) (small : m ≤ 7) : D.LoopsAt 9 := by
  intro v w d r hv start eq long
  obtain ⟨a, b, ha, hab, hb, za, zb⟩ := D.two_zeros c hv eq 1 (by omega)
  obtain ⟨e, f, he, hef, hf, ze, zf⟩ := D.two_zeros c hv eq 4 (by omega)
  obtain ⟨g, h, hg, hgh, hh, zg, zh⟩ := D.two_zeros c hv eq 7 (by omega)
  let cut (i : Nat) := if i = 0 then 0 else if i = 1 then a else if i = 2 then b
    else if i = 3 then e else if i = 4 then f else if i = 5 then g else h
  have ordered (i j : Nat) (lt : i < j) (le : j ≤ 6) : cut i < cut j := by
    have adj (x : Nat) (l : x < 6) : cut x < cut (x+1) := by
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cut] <;> omega
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases last : i = j
      · exact last ▸ adj i (by omega)
      exact Nat.lt_trans (ih (by omega) (by omega)) (adj j (by omega))
  have bound (i : Nat) : cut i ≤ d := by
    unfold cut
    repeat' split
    all_goals omega
  have zero (i : Nat) : initial (v.drop (cut i)) r = 0 := by
    unfold cut
    repeat' split
    all_goals assumption
  obtain ⟨number, inj⟩ := D.live_budget c
  let vertex (i : Nat) : D.Vertex := ⟨D.run D.start (v.take i), ⟨_, rfl⟩,
    (D.prefix_iff _).mp ⟨v.drop i, by rwa [List.take_append_drop]⟩⟩
  let key (i : Nat) := (number (vertex (cut i))).val
  have bd (i : Nat) : key i < 6 := by unfold key; omega
  obtain ⟨i, j, lt, le, same⟩ := collision 6 key bd
  have matchState : vertex (cut i) = vertex (cut j) := inj (Fin.ext same)
  exact ⟨cut i, cut j, ordered i j lt le, bound j, congrArg Subtype.val matchState,
    (zero i).trans (zero j).symm⟩

/-- Every deterministic symbolic certificate has at least eight states
including the dead residual. This does not assert existence at eight. -/
theorem at_least_eight (c : Certificate D.accepts) : 8 ≤ m := by
  apply Classical.byContradiction
  intro small
  obtain ⟨_, p⟩ := D.records_of_loops c (D.nine_loops c (by omega)) 44
  have := p.needs_ten (by decide)
  omega

end SmallMachine1494Symbolic.Recognizer
