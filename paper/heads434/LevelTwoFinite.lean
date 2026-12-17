import LevelTwoBounds

/-!
# A common pair of windows for a state budget

Only finitely many reader tables occur at a fixed state budget. Readers
determine comparisons on positive inputs, which are the only inputs in
the window condition. Each table therefore needs at most one witness.
-/

namespace SmallMachineRank.Depth
open SmallMachineRegular (width)
open SmallMachineRank.Heads

/-- On unequal widths the comparison uses some fixed windows at both ends. -/
def SeesEnds (R : Rank) : Prop := ∃ k b : ℕ, EndsOnly k (fun _ => b) R

local instance (q : ℕ) : Finite (Reader q) := by
  apply Finite.of_injective (fun D : Reader q => (D.init,D.final,D.move))
  rintro ⟨i,f,t⟩ ⟨i',f',t'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

/-- Shrinking either window preserves equality of observations, even
when the larger windows overlap or exceed the width. -/
private lemma shrink_ends {k b m x y : ℕ} (km : k ≤ m) (bm : b ≤ m)
    (same : SameEnds m (fun _ => m) x y) : SameEnds k (fun _ => b) x y := by
  obtain ⟨w,bot,top⟩ := same
  refine ⟨w,?_,?_⟩
  · simpa only [List.take_take,min_eq_left bm] using congrArg (List.take b) bot
  · rw [w] at top ⊢
    simpa only [List.drop_drop,Nat.add_sub_of_le (Nat.sub_le_sub_left km (width y))] using
      congrArg (List.drop ((width y-k)-(width y-m))) top

/-- A witness for one comparison presented by a reader works for all
comparisons presented by that reader. -/
private lemma table_window {q : ℕ} (D : Reader q) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ R : Rank, Tail.Presents D R.cmp → SeesEnds R →
      EndsOnly m (fun _ => m) R := by
  by_cases h : ∃ S : Rank, Tail.Presents D S.cmp ∧ SeesEnds S
  · obtain ⟨S,present,k,b,uses⟩ := h
    refine ⟨max k b,?_⟩
    intro m hm R ok _ x y u v hx hy hu hv ne xu yv
    obtain ⟨km,bm⟩ := max_le_iff.mp hm
    rw [ok x y hx hy,ok u v hu hv,← present x y hx hy,← present u v hu hv]
    exact uses x y u v hx hy hu hv ne (shrink_ends km bm xu) (shrink_ends km bm yv)
  · exact ⟨0,fun _ _ R ok uses => False.elim (h ⟨R,ok,uses⟩)⟩

/-- One positive window length suffices at both ends for every rank
within the budget that admits any finite pair of windows. -/
theorem finite_windows (Q : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ R : Rank, R.states ≤ Q → SeesEnds R → EndsOnly m (fun _ => m) R := by
  choose n works using fun T : (Σ q : Fin (Q+1), Reader q.val) => table_window T.2
  obtain ⟨M,bound⟩ := Finite.exists_le n
  refine ⟨M+1,Nat.succ_pos _,?_⟩
  intro R budget uses
  obtain ⟨D,ok⟩ := R.ok.1
  let T : Σ q : Fin (Q+1), Reader q.val := ⟨⟨R.states,Nat.lt_succ_of_le budget⟩,D⟩
  exact works T (M+1) (Nat.le_succ_of_le (bound T)) R ok uses

end SmallMachineRank.Depth
