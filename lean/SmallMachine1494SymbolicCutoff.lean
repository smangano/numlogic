import SmallMachine1494SymbolicPrefix

/-!
# Finite test for one proposed regular lift certificate

The classical subset construction and shortest-counterexample argument
(Shallit, Rampersad and Xu, WORDS 2009, slide 20) applied to the padded
projection. Keep one parent state and a set of child-state/bit pairs.
The length cutoff measures parent tags, not the number of lifts.

https://cs.uwaterloo.ca/~shallit/Talks/words09.pdf#page=29
-/

namespace SmallMachine1494Symbolic.Recognizer
open SmallMachineSlow SmallMachine1494Lift

variable {m : Nat} (D : Recognizer m)

/-- A member of the subset after reading a parent prefix. The existential
padding also accounts for those waits when the prefix is empty. -/
def Possible (w : List Tag) (q : Fin m) (r : Bit) : Prop :=
  ∃ v d, D.run D.start v = q ∧ initial v r = 0 ∧ project v r = List.replicate d 0 ++ w

def Covered (w : List Tag) : Prop :=
  ∃ v d r, D.accepts v ∧ initial v r = 0 ∧ project v r = List.replicate d 0 ++ w

/-- For a shared continuation, every child for x can be spliced onto y
if the latter has all the possible state/bit pairs of the former. -/
private theorem splice_covered {x y w : List Tag}
    (pairs : ∀ q r, D.Possible x q r → D.Possible y q r)
    (h : D.Covered (x ++ w)) : D.Covered (y ++ w) := by
  obtain ⟨v,d,r,hv,h0,eq⟩ := h
  rw [← List.append_assoc] at eq
  obtain ⟨s,t,rfl,hs,ht⟩ := project_split eq
  rw [initial_append] at h0
  obtain ⟨u,e,run,init,proj⟩ :=
    pairs (D.run D.start s) (initial t r) ⟨s,d,rfl,h0,hs⟩
  refine ⟨u ++ t, e, r, ?_, ?_, ?_⟩
  · rw [accepts, run_append, run, ← run_append]
    exact hv
  · rwa [initial_append]
  · rw [project_append, proj, ht, List.append_assoc]

-- One base-four digit for each child's two boundary bits.
private theorem encode (n : Nat) :
    ∃ E : (Fin n → Bit → Prop) → Nat, (∀ f, E f < 4^n) ∧ Function.Injective E := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun _ => (by decide : 0 < 4^0), ?_⟩
    intro f g _
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨E, bound, inj⟩ := ih
    let digit (p : Bit → Prop) : Nat := (if p 0 then 1 else 0) + (if p 1 then 2 else 0)
    have small (p) : digit p < 4 := by unfold digit; split <;> split <;> decide
    let tail (f : Fin (n+1) → Bit → Prop) := fun i : Fin n => f i.succ
    refine ⟨fun f => 4 * E (tail f) + digit (f 0), ?_, ?_⟩
    · intro f
      change 4 * E (tail f) + digit (f 0) < 4^(n+1)
      rw [Nat.pow_succ]
      have := bound (tail f)
      have := small (f 0)
      omega
    · intro f g h
      change 4 * E (tail f) + digit (f 0) = 4 * E (tail g) + digit (g 0) at h
      have hf := small (f 0)
      have hg := small (g 0)
      have same : digit (f 0) = digit (g 0) := by omega
      have tails : tail f = tail g := inj (by omega)
      funext i
      cases i using Fin.cases with
      | succ i => exact congrFun tails i
      | zero =>
        funext b
        have : b = 0 ∨ b = 1 := (by decide : ∀ a : Bit, a = 0 ∨ a = 1) b
        rcases this with rfl | rfl <;> apply propext <;>
          unfold digit at same <;> split at same <;> split at same <;>
          split at same <;> split at same <;> simp_all

private theorem duplicate (w : List Tag) :
    ∃ i j, i < j ∧ j ≤ m * 4^m ∧
      D.run D.start (w.take i) = D.run D.start (w.take j) ∧
      D.Possible (w.take i) = D.Possible (w.take j) := by
  obtain ⟨E, bound, inj⟩ := encode m
  let st (i : Nat) := (D.run D.start (w.take i)).val
  let mark (i : Nat) := E (D.Possible (w.take i))
  have small (i) : mark i < 4^m := bound _
  let key (i : Nat) := 4^m * st i + mark i
  have bd (i) : key i < m * 4^m := by
    have h : st i < m := Fin.isLt _
    have up := Nat.mul_le_mul_left (4^m) h
    rw [Nat.mul_succ, Nat.mul_comm (4^m) m] at up
    unfold key
    have := small i
    omega
  obtain ⟨i,j,lt,le,eq⟩ := collision _ _ bd
  have div := congrArg (fun n => n / 4^m) eq
  have rem := congrArg (fun n => n % 4^m) eq
  have pos : 0 < 4^m := Nat.pow_pos (by decide)
  simp only [key, Nat.mul_add_div pos, Nat.div_eq_of_lt (small _), Nat.add_zero] at div
  simp only [key, Nat.mul_add_mod, Nat.mod_eq_of_lt (small _)] at rem
  exact ⟨i, j, lt, le, Fin.ext div, inj rem⟩

/-- A word with no accepted child always has a short witness of failure
in the same language. The bound depends only on the total state budget. -/
theorem short_failure {w : List Tag} (hw : D.accepts w) (bad : ¬ D.Covered w) :
    ∃ u, u.length < m * 4^m ∧ D.accepts u ∧ ¬ D.Covered u := by
  generalize he : w.length = k
  induction k using Nat.strongRecOn generalizing w with
  | ind k ih =>
    by_cases short : w.length < m * 4^m
    · exact ⟨w, short, hw, bad⟩
    obtain ⟨i,j,lt,le,eq,pairs⟩ := D.duplicate w
    have hi : i ≤ w.length := by omega
    refine @ih _ ?_ (w.take i ++ w.drop j) ?_ ?_ rfl
    · rw [List.length_append, List.length_take_of_le hi, List.length_drop]
      omega
    · rw [accepts, run_append, eq, ← run_append, List.take_append_drop]
      exact hw
    · intro h
      have := D.splice_covered (y := w.take j) (fun q r => by rw [pairs]; exact id) h
      exact bad (by rwa [List.take_append_drop] at this)

theorem certificate_iff :
    Certificate D.accepts ↔ D.accepts [1] ∧
      ∀ w, w.length < m * 4^m → D.accepts w → D.Covered w := by
  constructor
  · intro c
    exact ⟨c.base, fun w _ => c.closed w⟩
  · rintro ⟨base,test⟩
    refine ⟨base, fun w hw => ?_⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨u,lt,hu,miss⟩ := D.short_failure hw bad
    exact miss (test u lt hu)

end SmallMachine1494Symbolic.Recognizer
