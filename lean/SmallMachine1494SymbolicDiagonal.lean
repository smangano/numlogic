import Std

/-!
# Compactness for two streams over finite alphabets

This is the finite-alphabet diagonal argument, equivalently the
finitely branching tree principle of D. Kőnig (1927), Lemma A.
Starting with a sequence of pairs of streams, keep arbitrarily late
indices agreeing on one more coordinate at each stage. The limit
need not equal any member of the original sequence.
-/

namespace SmallMachine1494Symbolic

private def Cofinal (P : Nat → Prop) := ∀ n : Nat, ∃ k ≥ n, P k

private theorem cofinal_on {P : Nat → Prop} (many : Cofinal P)
    {r : Nat} (x : Nat → Fin r) : ∃ q, Cofinal (fun k => P k ∧ x k = q) := by
  apply Classical.byContradiction
  intro none
  -- If every color disappears, eventually all remaining values are ≥ r.
  have avoid (m : Nat) (bound : m ≤ r) :
      ∃ n : Nat, ∀ k ≥ n, P k → m ≤ (x k).val := by
    induction m with
    | zero => exact ⟨0, fun _ _ _ => Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨n,hn⟩ := ih (by omega)
      have rare : ¬ Cofinal (fun k => P k ∧ x k = ⟨m,bound⟩) :=
        fun h => none ⟨_,h⟩
      obtain ⟨t,ht⟩ := Classical.not_forall.mp rare
      refine ⟨max n t, ?_⟩
      intro k hk p
      have low := hn k (by omega) p
      have ne : (x k).val ≠ m := fun e => ht ⟨k, by omega, p, Fin.ext e⟩
      omega
  obtain ⟨n,hn⟩ := avoid r (Nat.le_refl _)
  obtain ⟨k,hk,p⟩ := many n
  exact Nat.not_le_of_lt (x k).isLt (hn k hk p)

/-- Some color recurs at arbitrarily late indices. -/
theorem cofinal_color {r : Nat} (x : Nat → Fin r) :
    ∃ q, ∀ n : Nat, ∃ k ≥ n, x k = q := by
  obtain ⟨q,h⟩ := cofinal_on (P := fun _ => True) (fun n => ⟨n, Nat.le_refl _, trivial⟩) x
  refine ⟨q, fun n => ?_⟩
  obtain ⟨k,hk,_,eq⟩ := h n
  exact ⟨k,hk,eq⟩

/-- One pair of streams whose every joint prefix occurs arbitrarily late.
The same index k witnesses both prefixes and all their coordinates. -/
theorem finite_diagonal {a b : Nat} (x : Nat → Nat → Fin a) (y : Nat → Nat → Fin b) :
    ∃ (s : Nat → Fin a) (t : Nat → Fin b), ∀ L N : Nat, ∃ k ≥ N,
      ∀ i < L, x k i = s i ∧ y k i = t i := by
  let Pool := { P : Nat → Prop // Cofinal P }
  have pick (i : Nat) (p : Pool) : ∃ q : Fin a × Fin b,
      Cofinal (fun k => p.val k ∧ x k i = q.1 ∧ y k i = q.2) := by
    obtain ⟨u,hu⟩ := cofinal_on p.property (fun k => x k i)
    obtain ⟨v,hv⟩ := cofinal_on hu (fun k => y k i)
    refine ⟨(u,v), fun n => ?_⟩
    obtain ⟨k,hk,⟨pk,ex⟩,ey⟩ := hv n
    exact ⟨k,hk,pk,ex,ey⟩
  let first : Pool := ⟨fun _ => True, fun n => ⟨n, Nat.le_refl _, trivial⟩⟩
  let pools : Nat → Pool :=
    Nat.rec first (fun i p => ⟨_, Classical.choose_spec (pick i p)⟩)
  let pair := fun i => Classical.choose (pick i (pools i))
  have agree (L k : Nat) (keep : (pools L).val k) :
      ∀ i < L, x k i = (pair i).1 ∧ y k i = (pair i).2 := by
    induction L with
    | zero => intro i hi; omega
    | succ L ih =>
      change (pools L).val k ∧ x k L = (pair L).1 ∧ y k L = (pair L).2 at keep
      intro i hi
      by_cases eq : i = L
      · subst i
        exact keep.2
      exact ih keep.1 i (by omega)
  refine ⟨fun i => (pair i).1, fun i => (pair i).2, fun L N => ?_⟩
  obtain ⟨k,hk,keep⟩ := (pools L).property N
  exact ⟨k,hk,agree L k keep⟩

end SmallMachine1494Symbolic
