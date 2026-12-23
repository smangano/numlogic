import SmallMachine13814Columns

/-!
# The three endings and two five-bit extensions for 13814

The finite tables are literal evaluations of the column equations.
They give necessary and sufficient recursions because each listed block
retains the exact equations for its high part.
-/

namespace SmallMachine13814.Columns

def alt : Row := ⟨0,1,0,1,0,1⟩
def base : Row := ⟨29,10,23,9,20,27⟩
def shortA : Row := ⟨0,1,1,0,0,0⟩
def shortB : Row := ⟨1,0,0,1,1,1⟩
def long : Row := ⟨3,5,11,13,3,3⟩
def left : Row := ⟨23,9,21,26,29,11⟩
def right : Row := ⟨15,21,27,29,11,23⟩

set_option maxHeartbeats 0 in
theorem initial_table : blocks 5 start =
    [(alt,stop), (base.rot.rot.rot.rot,hub.rot.rot.rot.rot),
     (base.rot,hub.rot), (alt.rot,stop),
     (base.rot.rot.rot,hub.rot.rot.rot), (base,hub),
     (base.rot.rot,hub.rot.rot), (base.rot.rot.rot.rot.rot,hub.rot.rot.rot.rot.rot)] := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem hub_table : blocks 5 hub =
    [(shortA,stop), (shortB,stop), (left,hub.rot.rot),
     (long,stop), (right,hub.rot.rot.rot)] := by
  decide +kernel

private theorem stopped (x : Row) : Holds stop x ↔ x = zero := by
  constructor
  · suffices ∀ n, total x = n → Holds stop x → x = zero from this _ rfl
    intro n
    induction n using Nat.strongRecOn generalizing x with
    | ind n ih =>
      intro en h
      by_cases z : x = zero
      · exact z
      obtain ⟨b,hb,y,hy,rfl⟩ := (split stop x).mp h
      rw [show options stop = [⟨0,0,0,0,0,0⟩] by decide +kernel,
        List.mem_singleton] at hb
      subst b
      have : total y < n := by
        simp [total, prepend, join, Six.map, zero] at en z ⊢
        omega
      have := ih _ this y rfl hy
      subst y
      rfl
  · rintro rfl
    unfold Holds
    decide +kernel

private def Push (x : Row) (s : Cut) (g : Row → Row) : Prop :=
  ∃ y, Holds s y ∧ x = g y

private theorem extend_eq (x v : Row) (s : Cut) :
    Extends (2^5) x (v,s) ↔ Push x s (join 32 v) := Iff.rfl

private theorem push_rot (x : Row) (s : Cut) (g : Row → Row) :
    Push x s.rot g ↔ Push x s (fun y => g y.rot) := by
  constructor
  · rintro ⟨y,h,e⟩
    exact ⟨y.rot.rot.rot.rot.rot, (rotate ..).mp h, e⟩
  · rintro ⟨y,h,e⟩
    exact ⟨_, (rotate ..).mpr h, e⟩

private theorem push_stop (x v : Row) :
    Push x stop (join 32 v) ↔ x = v := by
  simp [Push, stopped, join, zero]

def extendL (y : Row) : Row := join 32 left y.rot.rot
def extendR (y : Row) : Row := join 32 right y.rot.rot.rot
def cycle (y : Row) : Row := join 32 base y

/-- The entire language of tails. All arithmetic acts coordinatewise. -/
inductive Tail : Row → Prop
  | a : Tail shortA
  | b : Tail shortB
  | c : Tail long
  | l {y : Row} : Tail y → Tail (extendL y)
  | r {y : Row} : Tail y → Tail (extendR y)

private theorem hub_cases (x : Row) :
    Holds hub x ↔ x = shortA ∨ x = shortB ∨
      (∃ y, Holds hub y ∧ x = extendL y) ∨ x = long ∨
      (∃ y, Holds hub y ∧ x = extendR y) := by
  rw [peel 5, hub_table]
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left,
    extend_eq, push_rot, push_stop]
  rfl

theorem hub_iff (x : Row) : Holds hub x ↔ Tail x := by
  constructor
  · suffices ∀ n, total x = n → Holds hub x → Tail x from this _ rfl
    intro n
    induction n using Nat.strongRecOn generalizing x with
    | ind n ih =>
      intro en h
      rcases (hub_cases x).mp h with rfl|rfl|⟨y,hy,rfl⟩|rfl|⟨y,hy,rfl⟩
      · exact .a
      · exact .b
      · have lt : total y < n := by
          simp [total, extendL, join, left, Six.rot] at en ⊢
          omega
        exact .l (ih _ lt _ rfl hy)
      · exact .c
      · have lt : total y < n := by
          simp [total, extendR, join, right, Six.rot] at en ⊢
          omega
        exact .r (ih _ lt _ rfl hy)
  · intro h
    induction h with
    | a => exact (hub_cases _).mpr (.inl rfl)
    | b => exact (hub_cases _).mpr (.inr (.inl rfl))
    | c => exact (hub_cases _).mpr (.inr (.inr (.inr (.inl rfl))))
    | l _ ih => exact (hub_cases _).mpr (.inr (.inr (.inl ⟨_,ih,rfl⟩)))
    | r _ ih => exact (hub_cases _).mpr (.inr (.inr (.inr (.inr ⟨_,ih,rfl⟩))))

def Rotation (x y : Row) : Prop :=
  x = y ∨ x = y.rot ∨ x = y.rot.rot ∨ x = y.rot.rot.rot ∨
  x = y.rot.rot.rot.rot ∨ x = y.rot.rot.rot.rot.rot

private theorem reorder (a b c d e f g h : Prop) :
    (a ∨ b ∨ c ∨ d ∨ e ∨ f ∨ g ∨ h) ↔ (a ∨ d ∨ f ∨ c ∨ g ∨ e ∨ b ∨ h) := by
  grind

theorem start_iff (x : Row) : Holds start x ↔
    x = alt ∨ x = alt.rot ∨ ∃ y, Tail y ∧ Rotation x (cycle y) := by
  rw [peel 5, initial_table]
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left,
    extend_eq, push_rot, push_stop]
  simp only [Push, hub_iff, Rotation, and_or_left, exists_or]
  exact reorder ..

end SmallMachine13814.Columns
