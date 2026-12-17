import SmallMachineRankHeads

/-!
# Which first tapes give bounded reward?

The two subsets in the deterministic state record which controls are
reachable, and which are reachable via a control where an input-silent
loop can earn a positive reward. Arbitrary second-tape moves are built
into the start state and the single-bit tables. The construction proves
existence of a finite recognizing automaton, without computing its tables.
-/

namespace SmallMachineRank.Heads

variable {q : Nat} {D : Reader q} {s t : Fin q} {x y : List Bool}

private def Reach (D : Reader q) (s : Fin q) (x : List Bool) (t : Fin q) : Prop :=
  ∃ z n, Path D s x z n t

private theorem reach_join :
    Reach D s (x ++ y) t ↔ ∃ u, Reach D s x u ∧ Reach D u y t := by
  constructor
  · rintro ⟨z,n,p⟩
    obtain ⟨u,_,_,_,_,_,_,left,right⟩ := split_tape p rfl
    exact ⟨u,⟨_,_,left⟩,⟨_,_,right⟩⟩
  · rintro ⟨u,⟨_,_,left⟩,⟨_,_,right⟩⟩
    exact ⟨_,_,append left right⟩

private def Marked (D : Reader q) (s : Fin q) (x : List Bool) (t : Fin q) : Prop :=
  ∃ a b, x = a ++ b ∧ ∃ u, Reach D s a u ∧
    (∃ z n, Path D u [] z n u ∧ n ≠ 0) ∧ Reach D u b t

private theorem marked_join :
    Marked D s (x ++ y) t ↔
    ∃ u, (Marked D s x u ∧ Reach D u y t) ∨ (Reach D s x u ∧ Marked D u y t) := by
  constructor
  · rintro ⟨a,b,eq,i,front,loop,back⟩
    rcases List.append_eq_append_iff.mp eq with ⟨c,ha,hy⟩ | ⟨c,hx,hb⟩
    · rw [ha] at front
      obtain ⟨u,left,right⟩ := reach_join.mp front
      exact ⟨u, .inr ⟨left, c,b,hy,i,right,loop,back⟩⟩
    · rw [hb] at back
      obtain ⟨u,left,right⟩ := reach_join.mp back
      exact ⟨u, .inl ⟨⟨a,c,hx,i,front,loop,left⟩, right⟩⟩
  · rintro ⟨u, (⟨⟨a,b,rfl,i,front,loop,mid⟩,back⟩ | ⟨front,⟨a,b,rfl,i,mid,loop,back⟩⟩)⟩
    · exact ⟨a,b ++ y,List.append_assoc _ _ _,i,front,loop,reach_join.mpr ⟨u,mid,back⟩⟩
    · exact ⟨x ++ a,b,(List.append_assoc _ _ _).symm,i,reach_join.mpr ⟨u,front,mid⟩,
        loop,back⟩

private theorem bounded_iff_unmarked :
    Bounded D x ↔ ∀ t, D.final t → ¬Marked D D.init x t := by
  rw [Bounded,bounded_iff_clean]
  constructor
  · rintro clean t done ⟨a,b,eq,u,⟨_,_,left⟩,⟨_,_,loop,pos⟩,⟨_,_,right⟩⟩
    exact pos (clean a b eq u t done _ _ _ _ _ _ left loop right)
  · intro h a b eq u t done _ _ _ i j k left loop right
    exact Classical.byContradiction fun pos =>
      h t done ⟨a,b,eq,u,⟨_,i,left⟩,⟨_,j,loop,pos⟩,⟨_,k,right⟩⟩

private theorem cover_subsets {α : Type} (l : List α) :
    ∃ L : List (α → Prop), ∀ f : α → Prop, (∀ a, f a → a ∈ l) → f ∈ L := by
  induction l with
  | nil =>
    refine ⟨[fun _ => False], fun f hf => List.mem_singleton.mpr ?_⟩
    exact funext fun a => propext ⟨fun h => List.not_mem_nil (hf a h),False.elim⟩
  | cons a l ih =>
    obtain ⟨L,hL⟩ := ih
    refine ⟨L ++ L.map (fun g b => b = a ∨ g b), fun f hf => List.mem_append.mpr ?_⟩
    have tail (b) (h : f b) (ne : b ≠ a) : b ∈ l :=
      (List.mem_cons.mp (hf b h)).resolve_left ne
    by_cases yes : f a
    · refine .inr (List.mem_map.mpr ⟨fun b => f b ∧ b ≠ a, hL _ (fun b h =>
        tail b h.1 h.2), ?_⟩)
      funext b
      by_cases e : b = a
      · simp [e,yes]
      · simp [e]
    · exact .inl (hL _ (fun b h => tail b h (fun e => yes (e ▸ h))))

private abbrev Flags (q : Nat) := (Fin q → Prop) × (Fin q → Prop)

private theorem flags_finite (q : Nat) : ∃ l : List (Flags q), ∀ a, a ∈ l := by
  obtain ⟨L,hL⟩ := cover_subsets (List.finRange q)
  have all (f : Fin q → Prop) := hL f (fun a _ => List.mem_finRange a)
  exact ⟨L.flatMap fun f => L.map fun g => (f,g), fun a =>
    List.mem_flatMap.mpr ⟨a.1,all _,List.mem_map.mpr ⟨a.2,all _,rfl⟩⟩⟩

private def flags (D : Reader q) (x : List Bool) : Flags q :=
  (Reach D D.init x, Marked D D.init x)

private def advance (D : Reader q) (f : Flags q) (b : Bool) : Flags q :=
  (fun t => ∃ u, f.1 u ∧ Reach D u [b] t,
   fun t => ∃ u, (f.2 u ∧ Reach D u [b] t) ∨ (f.1 u ∧ Marked D u [b] t))

private theorem run_flags (D : Reader q) (x y : List Bool) :
    y.foldl (advance D) (flags D x) = flags D (x ++ y) := by
  induction y generalizing x with
  | nil => simp
  | cons b y ih =>
    have join : advance D (flags D x) b = flags D (x ++ [b]) := by
      exact Prod.ext (funext fun _ => propext reach_join.symm)
        (funext fun _ => propext marked_join.symm)
    rw [List.foldl_cons,join,ih,List.append_assoc]
    rfl

/-- Boundedness is a regular language of first tapes. -/
theorem bounded_regular (D : Reader q) :
    ∃ Q : Type, (∃ l : List Q, ∀ a, a ∈ l) ∧
    ∃ (init : Q) (step : Q → Bool → Q) (ok : Q → Prop),
      ∀ x : List Bool, Bounded D x ↔ ok (x.foldl step init) := by
  refine ⟨Flags q,flags_finite q,flags D [],advance D,
    fun f => ∀ t, D.final t → ¬f.2 t,fun x => ?_⟩
  rw [run_flags,List.nil_append]
  exact bounded_iff_unmarked

end SmallMachineRank.Heads
