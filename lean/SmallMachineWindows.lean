import SmallMachineSlow

/-!
# Rigidity of local scores under the two remaining growth rules

Use the common numbering A, B, C = 0, 1, 2, with all emitted bits retained.
If a function of a fixed-length word gives the same answer on its three
images from A, B and C, then the function is constant at that length.
This is the local step in the paper proof for additive window scores.
-/

namespace SmallMachineWindows
open SmallMachineSlow

def images (c : Nat) (q : State) : List Bit → List Bit
  | [] => []
  | b :: w => ⟨out c q b, Nat.mod_lt _ (by decide)⟩ :: images c (next c q b) w

theorem length_images (c : Nat) (q : State) (w : List Bit) :
    (images c q w).length = w.length := by
  induction w generalizing q <;> simp_all [images]

def Rule (c : Nat) : Prop :=
  (∀ q : State, ∀ d : Bit, ∃ b : Bit, out c q b = d.val) ∧
  next c 0 0 = 0 ∧ next c 1 0 = 0 ∧ out c 0 0 = 0 ∧ out c 1 0 = 1 ∧
  next c 2 0 = 1 ∧ next c 0 1 = 1 ∧ next c 1 1 = 2

instance (c : Nat) : Decidable (Rule c) := by unfold Rule; infer_instance

variable {c : Nat} {α : Type}

theorem Rule.onto (h : Rule c) (q : State) (v : List Bit) :
    ∃ w, images c q w = v := by
  induction v generalizing q with
  | nil => exact ⟨[],rfl⟩
  | cons d v ih =>
    obtain ⟨b,hb⟩ := h.1 q d
    obtain ⟨w,hw⟩ := ih (next c q b)
    exact ⟨b::w, by rw [images,hw]; exact congrArg (· :: v) (Fin.ext hb)⟩

def Agrees (c n : Nat) (f : List Bit → α) : Prop :=
  ∀ w : List Bit, w.length = n → f (images c 0 w) = f (images c 1 w) ∧
    f (images c 1 w) = f (images c 2 w)

theorem Rule.constant (h : Rule c) (n : Nat) (f : List Bit → α) (ha : Agrees c n f) :
    ∀ u v : List Bit, u.length = n → v.length = n → f u = f v := by
  induction n generalizing f with
  | zero =>
    intro u v hu hv
    simp at hu hv
    rw [hu,hv]
  | succ n ih =>
    have onto := h.onto
    obtain ⟨_,a0,b0,oa,ob,c0,a1,b1⟩ := h
    let g (u : List Bit) := f (0::u)
    have drop (d : Bit) (u : List Bit) (hu : u.length = n) : f (d::u) = g u := by
      obtain ⟨w, rfl⟩ := onto 0 u
      rw [length_images] at hu
      have eq := (ha (0::w) (by simp [hu])).1
      rw [images,images,a0,b0,show (⟨out c 0 0,_⟩ : Bit) = 0 from Fin.ext oa,
        show (⟨out c 1 0,_⟩ : Bit) = 1 from Fin.ext ob] at eq
      have hd : d = 0 ∨ d = 1 := (by decide : ∀ b : Bit, b = 0 ∨ b = 1) d
      rcases hd with rfl | rfl
      · rfl
      · exact eq.symm
    have hg : Agrees c n g := by
      intro w hw
      have ab := (ha (0::w) (by simp [hw])).2
      have bc := (ha (1::w) (by simp [hw])).1
      rw [images,images,b0,c0,drop _ _ (by rw [length_images,hw]),
        drop _ _ (by rw [length_images,hw])] at ab
      rw [images,images,a1,b1,drop _ _ (by rw [length_images,hw]),
        drop _ _ (by rw [length_images,hw])] at bc
      exact ⟨ab,bc⟩
    rintro (_|⟨d,u⟩) (_|⟨e,v⟩) hu hv <;> simp at hu hv
    rw [drop d u hu,drop e v hv]
    exact ih g hg _ _ hu hv

theorem two_rules (hc : c = 20358 ∨ c = 11286) (n : Nat)
    (f : List Bit → α) (ha : Agrees c n f) :
    ∀ u v : List Bit, u.length = n → v.length = n → f u = f v := by
  have rule : Rule c := by rcases hc with rfl | rfl <;> decide +kernel
  exact rule.constant n f ha

end SmallMachineWindows
