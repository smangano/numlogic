import DepthBudget
import DepthWidth
import DepthSame
import DepthUnion

/-!
# Two low-cost rankings for each modulus

Order widths by residue. Within one and the same width, break ties by
the ordinary integer comparison. Two distinct widths with the same
residue remain incomparable. Reversing the order is safe since a chain
can change its width only finitely often.
-/

namespace SmallMachineRank.Depth
open SmallMachineRegular (width width_pos)
open CollatzDescent

def combined (m : ℕ) (b : Bool) (x y : ℕ) := widthOrder m b x y ∨ same b x y

theorem combined_makes {m : ℕ} (hm : 0 < m) (b : Bool) :
    Makes (1+3*m+3) (combined m b) := by
  have fst := widthOrder_makes hm b
  have snd := same_makes b
  apply makes_union fst snd
  · intro x y z hx hy hz xy yz
    rcases xy with w | v <;> rcases yz with u | t
    · exact Or.inl (fst.2.2 x y z hx hy hz w u)
    · left
      simpa only [widthOrder, t.1] using w
    · left
      unfold widthOrder
      rw [v.1]
      exact u
    · exact Or.inr (snd.2.2 x y z hx hy hz v t)
  · have aux (x : ℕ) : ∀ z, width z = width x → Acc (Edge (combined m b)) z := by
      induction x using fst.2.1.induction with
      | h x outer =>
        intro z
        induction z using snd.2.1.induction with
        | h z inner =>
          intro eq
          constructor
          rintro y ⟨pos,py,h | h⟩
          · have px : 0 < x := width_pos.mp (eq ▸ width_pos.mpr pos)
            unfold widthOrder at h
            rw [eq] at h
            exact outer y ⟨px,py,h⟩ y rfl
          · exact inner y ⟨pos,py,h⟩ (h.1.symm.trans eq)
    exact ⟨fun x => aux x x rfl⟩

def ranks (m : ℕ) (hm : 0 < m) : List Rank :=
  [⟨1+3*m+3, combined m false, combined_makes hm false⟩,
   ⟨1+3*m+3, combined m true, combined_makes hm true⟩]

theorem ranks_per {m Q : ℕ} (hm : 0 < m) (limit : m ≤ Q) :
    per (3*Q+4) (ranks m hm) := by
  intro R h
  simp only [ranks,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> dsimp <;> omega

theorem ranks_cost {m : ℕ} (hm : 0 < m) : cost (ranks m hm) = 6*m+8 := by
  simp [ranks,cost]
  omega

private theorem hit {m x y : ℕ} (hm : 0 < m) (b : Bool) (c : combined m b x y) :
    ∃ R ∈ ranks m hm, R.cmp x y := by
  cases b
  · exact ⟨_, List.mem_cons_self .., c⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), c⟩

theorem hit_same {m x y : ℕ} (hm : 0 < m) (ne : x ≠ y) (eq : width x = width y) :
    ∃ R ∈ ranks m hm, R.cmp x y := by
  rcases lt_or_gt_of_ne ne with h | h
  · exact hit hm true (Or.inr ⟨eq,h⟩)
  · exact hit hm false (Or.inr ⟨eq,h⟩)

theorem hit_diff {m x y : ℕ} (hm : 0 < m) (ne : width x % m ≠ width y % m) :
    ∃ R ∈ ranks m hm, R.cmp x y := by
  obtain ⟨b,h⟩ := widthOrder_of_ne ne
  exact hit hm b (Or.inl h)

/-- The only arithmetic fact about T used in the covering construction. -/
theorem step_width (x : ℕ) :
    width (step x) ≤ width x + 1 ∧ width x ≤ width (step x) + 1 := by
  have eq : step x = SmallMachineFiveArithmetic.rule false x := by
    rcases Nat.mod_two_eq_zero_or_one x with even | odd
    · simp [step,SmallMachineFiveArithmetic.rule,even]
    · have e : step x = 3*(x/2)+2 := by rw [step,ite_eq_right (by omega)]; omega
      rw [e,show x = 2*(x/2)+1 by omega, SmallMachineFiveArithmetic.shortcut]
      congr 2
      omega
  rw [eq]
  exact collatz_unit x

theorem width_gap (x t : ℕ) :
    width (iterate x t) ≤ width x + t ∧ width x ≤ width (iterate x t) + t := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    have := step_width x
    have := ih (step x)
    rw [iterate_succ]
    omega

/-- Two ranks of 3m+4 states each cover every distinct forward pair
of depth less than m, regardless of the size of the input. -/
theorem two_cover {m : ℕ} (hm : 0 < m) : Covers (ranks m hm) (m-1) := by
  intro x t _ _ le ne
  by_cases h : width x = width (iterate x t)
  · exact hit_same hm ne h
  have := width_gap x t
  obtain ⟨b,d⟩ := widthOrder_covers (m := m) h (by omega) (by omega)
  exact hit hm b (Or.inl d)

end SmallMachineRank.Depth
