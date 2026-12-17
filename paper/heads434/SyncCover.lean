import SyncWitness

/-!
# A single orbit pair missed by every bounded synchronous comparison

After q common high ones a q-state deterministic reader is already on
a cycle. Appending a multiple of q! further ones to both tapes preserves
the answer. Iterating this extension would give an infinite descending
chain if the comparison accepted the orbit pair supplied by `witness`.

No transitivity is assumed, even for an individual comparison.
-/

namespace SmallMachineRank.SyncCover

open SmallMachineU.EnvelopeLower

private lemma repeats {q a e : ℕ} (f : ℕ → Fin q) (g : Fin q → Fin q)
    (step : ∀ i, f (i+1) = g (f i)) (ha : q ≤ a) (he : a.factorial ∣ e)
    (i : ℕ) : f (a + i*e) = f a := by
  obtain ⟨r,lt,eq⟩ := unary_loop f g step
  have shift (j : ℕ) : f (q+j) = f (r+j) := by
    induction j with
    | zero => exact eq.symm
    | succ j ih => rw [← Nat.add_assoc,← Nat.add_assoc,step,step,ih]
  have cycle (n : ℕ) : f (a + (q-r)*n) = f a := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := shift (a + (q-r)*n - r)
      rw [show r + (a + (q-r)*n - r) = a + (q-r)*n by omega, ih] at h
      rw [Nat.mul_succ, show a + ((q-r)*n + (q-r)) = q + (a + (q-r)*n - r) by omega]
      exact h
  have dvd : q-r ∣ i*e :=
    dvd_mul_of_dvd_right (dvd_trans (Nat.dvd_factorial (by omega) (by omega : q-r ≤ a)) he) _
  obtain ⟨k,hk⟩ := dvd
  rw [hk, cycle]

/-- The orbit pair is unnecessary for this implication. An arbitrary
pair of positive integers in this binary shape cannot be in a
well-founded synchronous comparison with at most a states. -/
theorem rejects {q a e x y : ℕ} {R : Rel} {p : List Bool}
    (D : DFA Bool q)
    (ok : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y))
    (wf : WellFounded (Edge R)) (ha : q ≤ a) (he : a.factorial ∣ e)
    (hx : 0 < x) (hy : 0 < y)
    (bx : bits x = p ++ List.replicate a true)
    (by' : bits y = p ++ List.replicate (a+e) true) : ¬ R x y := by
  intro rel
  let word (n : ℕ) := p ++ List.replicate n true
  let f (n : ℕ) := scan D D.init (word n) (word n)
  have step (i : ℕ) : f (i+1) = D.step (f i) (some true) (some true) := by
    have next : word (i+1) = word i ++ [true] := by
      simp only [word,List.replicate_succ',List.append_assoc]
    unfold f
    rw [next,scan_append _ _ _ _ _ _ rfl]
    rfl
  have evaluate (z w n : ℕ) (hz : 0 < z) (hw : 0 < w)
      (ez : bits z = word n) (ew : bits w = word (n+e)) :
      R z w ↔ D.final (scan D (f n) [] (List.replicate e true)) := by
    have next : word (n+e) = word n ++ List.replicate e true := by
      simp only [word,List.replicate_add,List.append_assoc]
    rw [← ok z w hz hw,DFA.Accepts,ez,ew,next,scan_after_shorter _ _ _ _ _ le_rfl]
  have accept := (evaluate x y a hx hy bx by').mp rel
  have words (i : ℕ) : ∃ z, 0 < z ∧ bits z = word (a+i*e) := by
    apply of_bits
    have pos := D.init.isLt
    unfold word
    rw [List.getLast?_append,List.getLast?_replicate,ite_eq_right (by omega)]
    rfl
  choose z pos spell using words
  have chain (i : ℕ) : Edge R (z (i+1)) (z i) := by
    refine ⟨pos _,pos _,?_⟩
    rw [evaluate _ _ _ (pos i) (pos (i+1)) (spell i)
      (by rw [spell,Nat.succ_mul,← Nat.add_assoc])]
    rw [repeats f (fun s => D.step s (some true) (some true)) step ha he]
    exact accept
  exact (wellFounded_iff_isEmpty_descending_chain.mp wf).false ⟨z,chain⟩

/-- For each state budget a, the *same* pair defeats all synchronous
comparisons with that budget. -/
theorem misses_budget (a B : ℕ) (ha : 0 < a) :
    ∃ x t : ℕ, 0 < t ∧ x ≠ CollatzDescent.iterate x t ∧
      (∀ i ≤ t, B < CollatzDescent.iterate x i) ∧
      ∀ q ≤ a, ∀ (D : DFA Bool q) (R : Rel),
        (∀ z w, 0 < z → 0 < w → (D.Accepts (bits z) w ↔ R z w)) →
        WellFounded (Edge R) → ¬ R x (CollatzDescent.iterate x t) := by
  obtain ⟨x,t,e,p,ht,he,dvd,above,bx,by'⟩ :=
    witness a a.factorial B ha (Nat.factorial_pos a)
  refine ⟨x,t,ht,?_,above,?_⟩
  · intro eq
    have len := congrArg List.length (bx.symm.trans ((congrArg bits eq).trans by'))
    simp only [List.length_append,List.length_replicate] at len
    omega
  intro q hq D R ok wf
  have hx : B < x := above 0 (by omega)
  exact rejects D ok wf hq dvd (by omega) (Nat.lt_of_le_of_lt (Nat.zero_le _) (above t le_rfl))
    bx by'

private lemma common_budget (rs : List Rel) (h : ∀ R ∈ rs, Regular R) :
    ∃ a : ℕ, 0 < a ∧ ∀ R ∈ rs, ∃ q ≤ a, ∃ D : DFA Bool q,
      ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y) := by
  induction rs with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons R rs ih =>
    obtain ⟨a,ha,budget⟩ := ih (fun S mem => h S (List.mem_cons_of_mem _ mem))
    obtain ⟨q,D,ok⟩ := h R (List.mem_cons_self ..)
    refine ⟨a+q,by omega,?_⟩
    intro S mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨q,by omega,D,ok⟩
    obtain ⟨r,hr,rest⟩ := budget S tail
    exact ⟨r,by omega,rest⟩

/-- Finite unions of well-founded synchronous relations cannot cover
all forward pairs of the shortcut Collatz map above a fixed cutoff. -/
theorem misses_regular (rs : List Rel)
    (h : ∀ R ∈ rs, Regular R ∧ WellFounded (Edge R)) (B : ℕ) :
    ∃ x t : ℕ, 0 < t ∧ x ≠ CollatzDescent.iterate x t ∧
      (∀ i ≤ t, B < CollatzDescent.iterate x i) ∧
      ∀ R ∈ rs, ¬ R x (CollatzDescent.iterate x t) := by
  obtain ⟨a,ha,budget⟩ := common_budget rs (fun R mem => (h R mem).1)
  obtain ⟨x,t,ht,ne,above,miss⟩ := misses_budget a B ha
  refine ⟨x,t,ht,ne,above,?_⟩
  intro R mem
  obtain ⟨q,hq,D,ok⟩ := budget R mem
  exact miss q hq D R ok (h R mem).2

end SmallMachineRank.SyncCover
