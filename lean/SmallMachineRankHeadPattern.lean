import SmallMachineRankHeads
import SmallMachineRankCone

/-!
# A pattern separating bounded sections of a two-head comparison

Split a path at the input letters. For each pair of control states and
each input label of length at most one, the possible output factors
either include every binary word or omit a fixed word. Concatenating
all the omitted words gives one test pattern for the whole machine.

A rich section is one containing every finite binary factor, possibly
in different outputs. A section which is not rich has a uniform bound
on disjoint copies of the test pattern, even if the section is infinite.
-/

namespace SmallMachineRank.Heads
open SmallMachineU.EnvelopeLower SmallMachineRank.Cone

abbrev Bin := List Bool

/-- A certificate for n disjoint occurrences of p, in order. -/
inductive Packs (p : Bin) : Bin → Nat → Prop where
  | zero (w) : Packs p w 0
  | more {w n} (a : Bin) (rest : Packs p w n) : Packs p ((a ++ p) ++ w) (n+1)

variable {p u v : Bin} {n : Nat}

theorem packs_length (ne : p ≠ []) (h : Packs p u n) : n ≤ u.length := by
  have pos := List.length_pos_iff.mpr ne
  induction h with
  | zero => omega
  | more _ _ ih => simp only [List.length_append]; omega

private theorem leading (a : Bin) (h : Packs p u n) : Packs p (a ++ u) n := by
  cases h with
  | zero => exact .zero _
  | more b h => simpa only [List.append_assoc] using Packs.more (a ++ b) h

private theorem missing (h : Packs p u n) (none : ¬p <:+: u) : n = 0 := by
  cases h with
  | zero => rfl
  | more a _ => exact False.elim (none (List.infix_append _ _ _))

/-- At most one copy can straddle the cut. -/
theorem strip_missing (h : Packs p (u ++ v) n) (none : ¬p <:+: u) :
    ∃ m, Packs p v m ∧ n ≤ m + 1 := by
  generalize eq : u ++ v = w at h
  cases h with
  | zero => exact ⟨0,.zero _,by decide⟩
  | @more w m a rest =>
    rcases List.append_eq_append_iff.mp eq with ⟨b,_,hv⟩ | ⟨b,hu,_⟩
    · exact ⟨m,hv.symm ▸ leading b rest, Nat.le_refl _⟩
    · exact False.elim (none (hu.symm ▸ List.infix_append a p b))

variable {q : Nat} {D : Reader q} {s t : Fin q}

/-- Every finite word occurs somewhere in a possible output of this path type. -/
def Full (D : Reader q) (s : Fin q) (x : Bin) (t : Fin q) : Prop :=
  ∀ w : Bin, ∃ y v, Path D s x y v t ∧ w <:+: y

def Separates (D : Reader q) (p : Bin) : Prop :=
  p ≠ [] ∧ ∀ s t (a : Option Bool) y v,
    Path D s a.toList y v t → p <:+: y → Full D s a.toList t

private theorem combine {α : Type} (l : List α) (P : α → Bin → Prop)
    (up : ∀ a u v, u <:+: v → P a u → P a v) (ok : ∀ a, ∃ u, P a u) :
    ∃ w, ∀ a ∈ l, P a w := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    obtain ⟨u,hu⟩ := ok a
    obtain ⟨v,hv⟩ := ih
    refine ⟨u ++ v,fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl|h
    · exact up _ _ _ List.infix_append_left hu
    · exact up _ _ _ List.infix_append_right (hv _ h)

theorem exists_pattern (D : Reader q) : ∃ p, Separates D p := by
  let labels : List (Option Bool) := [none,some false,some true]
  let types := (List.finRange q).flatMap fun i =>
    (List.finRange q).flatMap fun j => labels.map fun a => (i,j,a)
  let test := fun (z : Fin q × Fin q × Option Bool) (w : Bin) =>
    (∃ y v, Path D z.1 z.2.2.toList y v z.2.1 ∧ w <:+: y) →
      Full D z.1 z.2.2.toList z.2.1
  have up : ∀ a u v, u <:+: v → test a u → test a v := by
    rintro a u v sub ok ⟨y,b,path,larger⟩
    exact ok ⟨y,b,path,sub.trans larger⟩
  have ok : ∀ a, ∃ w, test a w := by
    intro a
    by_cases all : Full D a.1 a.2.2.toList a.2.1
    · exact ⟨[],fun _ => all⟩
    apply Classical.byContradiction
    intro h
    apply all
    intro w
    exact Classical.byContradiction (fun missing =>
      h ⟨w,fun found => False.elim (missing found)⟩)
  obtain ⟨w,hw⟩ := combine types test up ok
  refine ⟨true :: w, List.cons_ne_nil _ _, ?_⟩
  intro i j a y v path sub
  have mem : (i,j,a) ∈ types := by
    refine List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_flatMap.mpr
      ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨a,?_,rfl⟩⟩⟩
    cases a with
    | none => simp [labels]
    | some b => cases b <;> simp [labels]
  exact hw _ mem ⟨y,v,path,(show w <:+: true :: w from
    ⟨[true],[], by simp⟩).trans sub⟩

/-- If a run packs too many copies, its output can be changed to contain
any desired factor without altering its input or its end states. -/
theorem many_force_full (sep : Separates D p) {x y : Bin} {b : Nat}
    (path : Path D s x y b t) (pack : Packs p y n) (many : x.length < n) :
    Full D s x t := by
  induction x generalizing s y b n with
  | nil =>
    apply sep.2 s t none y b path
    exact Classical.byContradiction (fun h => (Nat.ne_of_gt many) (missing pack h))
  | cons a x ih =>
    obtain ⟨i,u,v,r,r',rfl,_,left,right⟩ :=
      split_tape path (show a :: x = [a] ++ x from rfl)
    by_cases sub : p <:+: u
    · intro w
      obtain ⟨z,f,part,factor⟩ := sep.2 _ _ (some a) _ _ left sub w
      exact ⟨_,_,append part right,factor.trans List.infix_append_left⟩
    · obtain ⟨m,rest,size⟩ := strip_missing pack sub
      simp only [List.length_cons] at many
      intro w
      obtain ⟨z,f,part,factor⟩ := ih right rest (by omega) w
      exact ⟨_,_,append left part,factor.trans List.infix_append_right⟩

private theorem max_pack (ne : p ≠ []) (u : Bin) :
    ∃ m, Packs p u m ∧ ∀ n, Packs p u n → n ≤ m := by
  suffices ∀ b, (∀ n, Packs p u n → n ≤ b) →
      ∃ m, Packs p u m ∧ ∀ n, Packs p u n → n ≤ m from
    this u.length (fun _ h => packs_length ne h)
  intro b
  induction b with
  | zero => exact fun bound => ⟨0,.zero _,bound⟩
  | succ b ih =>
    intro bound
    by_cases hit : Packs p u (b+1)
    · exact ⟨_,hit,bound⟩
    apply ih
    intro n h
    have := bound n h
    have neq : n ≠ b + 1 := fun e => hit (e ▸ h)
    omega

noncomputable def copies (p : Bin) (ne : p ≠ []) (x : Nat) : Nat :=
  Classical.choose (max_pack ne (bits x))

theorem copies_spec (ne : p ≠ []) (x : Nat) :
    Packs p (bits x) (copies p ne x) ∧ ∀ n, Packs p (bits x) n → n ≤ copies p ne x :=
  Classical.choose_spec (max_pack ne (bits x))

/-- Include the diagonal and restrict the second tape to canonical positive names. -/
def Presents (D : Reader q) (R : Rel) : Prop :=
  ∀ x, 0 < x → ∀ y : Bin, (∃ v, Accepts D (bits x) y v) ↔
    ∃ z, 0 < z ∧ (z = x ∨ R x z) ∧ bits z = y

def Rich (R : Rel) (x : Nat) : Prop :=
  ∀ w : Bin, ∃ y, 0 < y ∧ (y = x ∨ R x y) ∧ w <:+: bits y

variable {R : Rel} {x : Nat}

/-- A single exceptional output already implies richness. -/
theorem rich_of_many (present : Presents D R) (sep : Separates D p) (hx : 0 < x)
    {y : Nat} (hy : 0 < y) (rel : y = x ∨ R x y)
    (many : (bits x).length < copies p sep.1 y) : Rich R x := by
  obtain ⟨_,t,fin,path⟩ := (present x hx _).mpr ⟨y,hy,rel,rfl⟩
  intro w
  obtain ⟨u,b,part,sub⟩ := many_force_full sep path (copies_spec sep.1 y).1 many w
  obtain ⟨z,hz,below,rfl⟩ := (present x hx u).mp ⟨b,t,fin,part⟩
  exact ⟨z,hz,below,sub⟩

private def repeated (p : Bin) : Nat → Bin
  | 0 => []
  | n + 1 => p ++ repeated p n

private theorem repeat_pack (p v : Bin) (m : Nat) : Packs p (repeated p m ++ v) m := by
  induction m with
  | zero => exact .zero _
  | succ m ih => simpa [repeated] using Packs.more [] ih

theorem not_rich (ne : p ≠ []) (good : Good R (copies p ne) x) : ¬ Rich R x := by
  obtain ⟨b,bound⟩ := good.2
  intro rich
  obtain ⟨y,hy,below,a,c,eq⟩ := rich (repeated p (b+1))
  have pack : Packs p (bits y) (b+1) := by
    rw [← eq,List.append_assoc]
    exact leading a (repeat_pack p c (b+1))
  exact Nat.not_succ_le_self _ (Nat.le_trans ((copies_spec ne y).2 _ pack) (bound y hy below))

theorem good_iff_not_rich (present : Presents D R) (sep : Separates D p) (hx : 0 < x) :
    Good R (copies p sep.1) x ↔ ¬ Rich R x :=
  ⟨not_rich sep.1,fun h => ⟨hx,(bits x).length,fun _ hy rel =>
    Nat.le_of_not_gt (fun many => h (rich_of_many present sep hx hy rel many))⟩⟩

theorem envelope_le_length (present : Presents D R) (sep : Separates D p)
    (good : Good R (copies p sep.1) x) :
    envelope R (copies p sep.1) x ≤ (bits x).length := by
  obtain ⟨y,hy,rel,eq⟩ := envelope_attained good
  rw [← eq]
  exact Nat.le_of_not_gt (fun many => not_rich sep.1 good (rich_of_many present sep good.1 hy rel many))

/-- Force an arbitrarily long factor below a minimal rich section.
An extra word longer than the section's root rules out the diagonal. -/
theorem good_factors (present : Presents D R) (sep : Separates D p)
    (wf : WellFounded (Edge R)) (w : Bin) :
    ∃ y, Good R (copies p sep.1) y ∧ w <:+: bits y := by
  obtain ⟨x,hx,h⟩ := of_bits (w ++ [true]) (by simp)
  have found : w <:+: bits x := by rw [h]; exact List.infix_append_left
  clear h
  induction x using wf.induction with
  | h x ih =>
    by_cases good : Good R (copies p sep.1) x
    · exact ⟨x,good,found⟩
    have rich := Classical.byContradiction (fun nr => good ((good_iff_not_rich present sep hx).mpr nr))
    obtain ⟨y,hy,rel,sub⟩ := rich (w ++ true :: bits x)
    have ne : y ≠ x := by
      intro e
      subst y
      obtain ⟨l,r,eq⟩ := sub
      have := congrArg List.length eq
      simp only [List.length_append,List.length_cons] at this
      omega
    exact ih y ⟨hx,hy,rel.resolve_left ne⟩ hy (List.infix_append_left.trans sub)

end SmallMachineRank.Heads
