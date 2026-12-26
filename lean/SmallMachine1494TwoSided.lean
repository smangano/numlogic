import SmallMachine1494BlockCode

/-!
# The same codes act on two-sided shifts

Take all bi-infinite words whose finite blocks occur in u (Durand,
arXiv:0807.4430, §2.2). Each right ray is then in the one-sided orbit
closure. The one-sided code and its inverse act consistently on those
rays, with no increase in anticipation. Recurrence suffices to extend
the original generating word to a point of the two-sided shift.
-/

namespace SmallMachine1494TwoSided
open SmallMachineSlow SmallMachine1494Stream SmallMachine1494Separation
open SmallMachine1494Recurrent SmallMachine1494BlockCode

abbrev Bi := Int → Bit

def cut (x : Bi) (i : Int) : Sequence := fun k => x (i+k)

def InShift (x : Bi) (u : Sequence) : Prop := ∀ i, Included (cut x i) u

def translate (x : Bi) (d : Int) : Bi := fun i => x (i+d)

theorem cut_translate (x : Bi) (i d : Int) :
    cut (translate x d) i = cut x (i+d) := by
  funext k
  unfold cut translate
  rw [show i+↑k+d = i+d+↑k by omega]

theorem InShift.translate_mem {x : Bi} {u : Sequence} (h : InShift x u) (d : Int) :
    InShift (translate x d) u := by
  intro i
  rw [cut_translate]
  exact h _

def act (f : Code) (x : Bi) : Bi := fun i => f.run (cut x i) 0

theorem cut_act (f : Code) (x : Bi) (i : Int) :
    cut (act f x) i = f.run (cut x i) := by
  funext k
  change f.run (cut x (i+k)) 0 = _
  apply f.agree
  intro m _
  unfold cut
  rw [show i+(k : Int)+↑(0+m) = i+↑(k+m) by omega]

theorem window (f : Code) {x y : Bi} {i j : Int}
    (h : ∀ k : Nat, k ≤ f.delay → x (i+k) = y (j+k)) :
    act f x i = act f y j := by
  apply f.agree
  exact fun m hm => by simpa only [cut,Nat.zero_add] using h m (by omega)

theorem commutes (f : Code) (x : Bi) (d : Int) :
    act f (translate x d) = translate (act f x) d := by
  funext i
  change f.run (cut (translate x d) i) 0 = f.run (cut x (i+d)) 0
  rw [cut_translate]

variable {u v : Sequence} {f g : Code}

structure Inverses (u v : Sequence) (f g : Code) : Prop where
  forward : ∀ x, InShift x u → InShift (act f x) v ∧ act g (act f x) = x
  backward : ∀ x, InShift x v → InShift (act g x) u ∧ act f (act g x) = x

private theorem lift_one (h : ∀ z, Included z u → Included (f.run z) v ∧ g.run (f.run z) = z)
    (x : Bi) (hx : InShift x u) : InShift (act f x) v ∧ act g (act f x) = x := by
  constructor
  · intro i
    rw [cut_act]
    exact (h _ (hx i)).1
  · funext i
    change g.run (cut (act f x) i) 0 = x i
    rw [cut_act,(h _ (hx i)).2]
    simp [cut]

theorem lift (h : Between u v f g) : Inverses u v f g :=
  ⟨lift_one h.forward,lift_one h.backward⟩

theorem conjugate (h : Conjugate u v) : ∃ f g, Inverses u v f g := by
  obtain ⟨f,g,b⟩ := h
  exact ⟨f,g,lift b⟩

private def cons (b : Bit) (z : Sequence) : Sequence
  | 0 => b
  | i+1 => z i

/-- Some single preceding bit works for every prefix. Otherwise the two
excluded prefixes would also exclude every occurrence far enough right. -/
private theorem predecessor (r : Recurrent u) {z : Sequence} (h : Included z u) :
    ∃ w, Included w u ∧ shift w = z := by
  suffices ∃ b, ∀ n, ∃ t, Match (cons b z) u 0 t n by
    obtain ⟨b,e⟩ := this
    refine ⟨cons b z,?_,rfl⟩
    intro a n
    obtain ⟨t,m⟩ := e (a+n)
    refine ⟨t+a,fun k hk => ?_⟩
    simpa only [Nat.zero_add,Nat.add_assoc] using m (a+k) (by omega)
  apply Classical.byContradiction
  intro bad
  have fails (b : Bit) : ∃ n, ¬ ∃ t, Match (cons b z) u 0 t n := by
    apply Classical.byContradiction
    exact fun e => bad ⟨b,fun n => Classical.byContradiction fun p => e ⟨n,p⟩⟩
  obtain ⟨m,a⟩ := fails 0
  obtain ⟨n,b⟩ := fails 1
  obtain ⟨t,e⟩ := h.trans (return_shift r) 0 (m+n)
  have ok : Match (cons (u t) z) u 0 t (m+n) := by
    intro i hi
    rw [Nat.zero_add]
    cases i with
    | zero => rfl
    | succ i => simpa only [shift,Nat.zero_add] using e i (by omega)
  rcases (by decide : ∀ d : Bit, d = 0 ∨ d = 1) (u t) with p|p
  · rw [p] at ok
    exact a ⟨t,fun k hk => ok k (by omega)⟩
  · rw [p] at ok
    exact b ⟨t,fun k hk => ok k (by omega)⟩

theorem extension (r : Recurrent u) : ∃ x, InShift x u ∧ cut x 0 = u := by
  let S := {z : Sequence // Included z u}
  have step (z : S) : ∃ w : S, shift w.val = z.val := by
    obtain ⟨w,h,e⟩ := predecessor r z.property
    exact ⟨⟨w,h⟩,e⟩
  let past : Nat → S := Nat.rec ⟨u,contains u⟩ (fun _ z => Classical.choose (step z))
  have link (n : Nat) : shift (past (n+1)).val = (past n).val :=
    Classical.choose_spec (step (past n))
  let x : Bi := fun i => (past (-i).toNat).val i.toNat
  have align (n k : Nat) : x ((k : Int)-n) = (past n).val k := by
    induction n generalizing k with
    | zero => simp [x]
    | succ n ih =>
      cases k with
      | zero => simp [x,show (-(↑n+1 : Int)).toNat = 0 by omega]
      | succ k =>
        rw [show ((k+1 : Nat) : Int)-↑(n+1) = (k : Int)-n by omega,ih]
        exact congrFun (link n).symm k
  have first : cut x 0 = u := by
    funext k
    simpa only [cut,Int.zero_add,Int.ofNat_zero,Int.sub_zero] using align 0 k
  refine ⟨x,?_,first⟩
  intro i
  apply Included.trans _ (past (-i).toNat).property
  intro a n
  refine ⟨i.toNat+a,fun m _ => ?_⟩
  unfold cut
  rw [show i+↑(a+m) = ↑(i.toNat+a+m)-↑(-i).toNat by omega,align]

end SmallMachine1494TwoSided
