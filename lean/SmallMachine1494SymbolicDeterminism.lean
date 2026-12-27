import SmallMachine1494SymbolicSpacing

/-!
# The deterministic transition rule on a single labeled word

This is the one-path version of the DFA identification constraints
in Heule and Verwer, Exact DFA Identification Using SAT Solvers, §3,
and Costa Florêncio and Verwer, Regular inference as vertex coloring,
Definition 3. The additional inequalities here are forbidden splices.

Colors are indexed by the number of labels already read. The last
cut participates in crossings but has no outgoing transition. Values
of the indexing function past the end of the word are irrelevant.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

variable {w : List Tag} {r d : Nat}

/-- On observed edges the color and label determine the next color. -/
def SuccessorRule (w : List Tag) (c : Nat → Fin r) : Prop :=
  ∀ i j (hi : i < w.length) (hj : j < w.length),
    c i = c j → w[i] = w[j] → c (i+1) = c (j+1)

/-- Missing transitions may be filled arbitrarily. No choice of
accepting states or behavior of paths outside this word is imposed. -/
theorem successorRule_iff {c : Nat → Fin r} :
    SuccessorRule w c ↔ ∃ step : Fin r → Tag → Fin r,
      ∀ i (hi : i < w.length), c (i+1) = step (c i) w[i] := by
  classical
  constructor
  · intro rule
    let Seen (q : Fin r) (t : Tag) (i : Nat) :=
      ∃ h : i < w.length, c i = q ∧ w[i] = t
    let step (q : Fin r) (t : Tag) :=
      if h : ∃ i, Seen q t i then c (h.choose+1) else q
    refine ⟨step, ?_⟩
    intro i hi
    have h : ∃ j, Seen (c i) w[i] j := ⟨i, hi, rfl, rfl⟩
    obtain ⟨hj, eq, tag⟩ := h.choose_spec
    rw [show step (c i) w[i] = c (h.choose+1) by exact dif_pos h]
    exact rule i _ hi hj eq.symm tag.symm
  · rintro ⟨step, follows⟩ i j hi hj same label
    rw [follows i hi, follows j hj, same, label]

/-- Each pair of equal colors must permit both directed crossings.
Use one coloring on the entire word, including its endpoints. -/
def DeterministicColors (w : List Tag) (d r : Nat) : Prop :=
  ∃ c : Nat → Fin r, SuccessorRule w c ∧ ∀ i j, i ≤ w.length → j ≤ w.length →
    c i = c j → LiftDepth d (w.take i ++ w.drop j)

/-- Keeping a suffix just shifts the cut indices. In particular it
does not require assigning the original start color to the suffix. -/
theorem DeterministicColors.suffix {p : List Tag}
    (h : DeterministicColors (p ++ w) d r) : DeterministicColors w d r := by
  obtain ⟨c,rule,splice⟩ := h
  refine ⟨fun i => c (p.length+i), ?_, ?_⟩
  · intro i j hi hj eq label
    have il : p.length+i < (p ++ w).length := by simpa
    have jl : p.length+j < (p ++ w).length := by simpa
    refine rule (p.length+i) (p.length+j) il jl eq ?_
    rw [List.getElem_append_right (Nat.le_add_right _ i),
        List.getElem_append_right (Nat.le_add_right _ j)]
    simpa using label
  · intro i j hi hj eq
    have lift := splice (p.length+i) (p.length+j) (by simpa) (by simpa) eq
    rw [List.take_length_add_append, List.drop_length_add_append, List.append_assoc] at lift
    exact lift.segment ⟨p, [], by simp⟩

/-- A reader supplies one consistent coloring by following the
*same* occurrence from its left context through every cut. -/
theorem Recognizer.deterministic_colors {m : Nat} (A : Recognizer m)
    (cert : Certificate A.accepts) (occurs : Factors A.accepts w) (k : Nat)
    (budget : m-1 ≤ r) : DeterministicColors w k r := by
  obtain ⟨p, s, mem⟩ := occurs
  obtain ⟨number, inj⟩ := A.live_budget cert
  let q (i : Nat) := A.run A.start (p ++ w.take i)
  have right (i : Nat) : A.final (A.run (q i) (w.drop i ++ s)) := by
    unfold q
    rw [← run_append, List.append_assoc, ← List.append_assoc (w.take i),
      List.take_append_drop]
    simpa only [accepts, List.append_assoc] using mem
  let v (i : Nat) : A.Vertex := ⟨q i, ⟨_, rfl⟩, ⟨_, right i⟩⟩
  let c (i : Nat) := Fin.castLE budget (number (v i))
  have same (i j : Nat) (e : c i = c j) : q i = q j :=
    congrArg Subtype.val (inj (show number (v i) = number (v j) from
      Fin.ext (congrArg (@Fin.val r) e)))
  refine ⟨c, ?_, ?_⟩
  · intro i j hi hj eq label
    have next (a : Nat) (ha : a < w.length) : q (a+1) = A.step (q a) w[a] := by
      unfold q
      rw [List.take_succ_eq_append_getElem ha, ← List.append_assoc, run_append]
      rfl
    have e : v (i+1) = v (j+1) := by
      apply Subtype.ext
      change q (i+1) = q (j+1)
      rw [next i hi, next j hj, same i j eq, label]
    exact congrArg (fun z => Fin.castLE budget (number z)) e
  · intro i j _ _ eq
    apply cert.factor_depth
    refine ⟨p, s, ?_⟩
    rw [accepts, ← List.append_assoc p (w.take i), List.append_assoc, run_append]
    change A.final (A.run (q i) (w.drop j ++ s))
    rw [same i j eq]
    exact right j

end SmallMachine1494Symbolic
