import SmallMachineRankFlank
import SmallMachineRankShift

/-!
# A run of ones between two copies of a guard

All words are read low bit first. Minimize among positive seeds containing
u 1^j u for some j ≥ W. A lower word cannot contain u 1^q u entirely
against padding. Pumping keeps both copies of u in place on either side
of the lengthened run. Allowing j ≥ W matters because the loop need not
permit an extension to exactly W.

The exclusion depends only on the relation between comparator states
induced by the seed, with every possible matching reply. This allows
bounded replacements for both flanks and for the surplus j − W.
-/
namespace SmallMachineRank.Low.Guard
open SmallMachineRegular SmallMachineU.EnvelopeLower

variable {q : Nat} (D : DFA Bool q)

def block (u : List Bool) (j : Nat) : List Bool :=
  u ++ List.replicate j true ++ u

def Contains (u : List Bool) (W : Nat) (w : List Bool) : Prop :=
  ∃ a b : List Bool, ∃ j, W ≤ j ∧ w = a ++ block u j ++ b

def Padded (u : List Bool) (q n : Nat) (v : List Bool) : Prop :=
  ∃ a b : List Bool, v = a ++ block u q ++ b ∧ n ≤ a.length

def Excludes (u w : List Bool) : Prop :=
  ∀ a b : List Bool, Valid b → w.length ≤ a.length →
    ¬ D.final (scan D D.init w (a ++ block u q ++ b))

theorem canonical {u b : List Bool} (hu : u.getLast? = some true) (hb : Valid b)
    (a : List Bool) (j : Nat) : (a ++ block u j ++ b).getLast? = some true := by
  rcases hb with rfl | last
  · rw [List.append_nil,List.getLast?_append,block,List.getLast?_append,hu]
    rfl
  rw [List.getLast?_append,last]
  rfl

/-- The same prefix and suffix surround the longer guarded run. -/
theorem lengthen {w a : List Bool} (u b : List Bool) (le : w.length ≤ a.length)
    (acc : D.final (scan D D.init w (a ++ block u q ++ b))) (W : Nat) :
    ∃ j, W ≤ j ∧ D.final (scan D D.init w (a ++ block u j ++ b)) := by
  let f := fun i => scan D D.init w ((a ++ u) ++ List.replicate i true)
  let g := fun s => D.step s none (some true)
  have len (i) : w.length ≤ ((a ++ u) ++ List.replicate i true).length := by
    simp only [List.length_append]; omega
  have step (i : Nat) : f (i+1) = g (f i) := by
    unfold f g
    rw [List.replicate_succ',← List.append_assoc,scan_after_shorter _ _ _ _ _ (len i)]
    rfl
  have split (i : Nat) : scan D D.init w (a ++ block u i ++ b) =
      scan D (f i) [] (u ++ b) := by
    unfold block f
    rw [← scan_after_shorter _ _ _ _ _ (len i)]
    simp only [List.append_assoc]
  obtain ⟨j,_,ge,e⟩ := unary_many f g step W
  refine ⟨j,ge,?_⟩
  rwa [split,e,← split]

def Minimal (R : Rel) (u : List Bool) (W x : Nat) : Prop :=
  0 < x ∧ Contains u W (bits x) ∧
    ∀ y, 0 < y → Contains u W (bits y) → ¬R x y

theorem minimal_word {R : Rel} (wf : WellFounded (Edge R)) {u : List Bool}
    (hu : u.getLast? = some true) (W : Nat) : ∃ x, Minimal R u W x := by
  apply Classical.byContradiction
  intro none
  have impossible (x : Nat) : 0 < x → Contains u W (bits x) → False := by
    induction x using wf.induction with
    | h x ih =>
      intro hx cx
      apply none
      exact ⟨x,hx,cx,fun y hy cy lower => ih y ⟨hx,hy,lower⟩ hy cy⟩
  obtain ⟨x,hx,e⟩ := of_bits _ (canonical hu (b:=[]) (Or.inl rfl) [] W)
  exact impossible x hx ⟨[],[],W,Nat.le_refl _,e⟩

theorem exclusion {R : Rel}
    (ok : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y))
    {u : List Bool} (hu : u.getLast? = some true) {W x : Nat}
    (m : Minimal R u W x) : Excludes D u (bits x) := by
  intro a b hb le acc
  obtain ⟨j,ge,lower⟩ := lengthen D u b le acc W
  obtain ⟨y,hy,ey⟩ := of_bits _ (canonical hu hb a j)
  apply m.2.2 y hy ⟨a,b,j,ge,ey⟩
  apply (ok _ _ m.1 hy).mp
  unfold DFA.Accepts
  rwa [ey]

/-- Only the bits facing the seed need to change to reproduce a response
against an equivalent seed. The entire padded suffix stays fixed. -/
theorem exclusion_of_link {u w z : List Bool} (safe : Excludes D u w)
    (same : Link D w = Link D z) : Excludes D u z := by
  intro a b valid le acc
  have len : z.length = (a.take z.length).length := by rw [List.length_take]; omega
  have reach : Link D w D.init (scan D D.init z (a.take z.length)) := by
    rw [same]
    exact ⟨_,len,rfl⟩
  obtain ⟨v,lv,eq⟩ := reach
  apply safe (v ++ a.drop z.length) b valid (by rw [List.length_append]; omega)
  rw [List.append_assoc v,List.append_assoc v,scan_after_shorter _ _ _ _ _ (Nat.le_of_eq lv),eq,
      ← scan_after_shorter _ _ _ _ _ (Nat.le_of_eq len),← List.append_assoc,← List.append_assoc,
      List.take_append_drop]
  exact acc

theorem no_lower {R : Rel}
    (ok : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y))
    {u : List Bool} {x : Nat} (hx : 0 < x) (safe : Excludes D u (bits x)) :
    ∀ y, 0 < y → Padded u q (width x) (bits y) → ¬R x y := by
  rintro y hy ⟨a,b,e,le⟩ lower
  have last := bits_last hy
  rw [e] at last
  apply safe a b (valid_tail last) (by rwa [bits_length])
  have acc := (ok _ _ hx hy).mpr lower
  unfold DFA.Accepts at acc
  rwa [e] at acc

private theorem replicate_sum (m n : Nat) :
    List.replicate (m+n) true = List.replicate m true ++ List.replicate n true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,List.replicate_succ',ih,List.replicate_succ',List.append_assoc]

/-- Replacing either flank, the surplus ones, or both copies of the
guard by words inducing the same relation preserves the seed relation. -/
theorem link_substitution {a a' b b' u u' : List Bool} {m n : Nat}
    (ha : Link D a = Link D a') (hb : Link D b = Link D b')
    (hu : Link D u = Link D u')
    (hr : Link D (List.replicate m true) = Link D (List.replicate n true)) (W : Nat) :
    Link D (a ++ block u (W+m) ++ b) = Link D (a' ++ block u' (W+n) ++ b') := by
  funext s t
  rw [block,block,replicate_sum W m,replicate_sum W n]
  simp only [link_append,ha,hb,hu,hr]

private theorem bounded_word {R : Rel}
    (ok : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y))
    (wf : WellFounded (Edge R)) :
    ∃ n : Nat, ∀ u : List Bool, u.getLast? = some true → ∀ W : Nat,
      ∃ (a b : List Bool) (j : Nat), a.length ≤ n ∧ b.length ≤ n ∧
        W ≤ j ∧ j ≤ W+n ∧ Valid b ∧ Excludes D u (a ++ block u j ++ b) := by
  obtain ⟨l,low⟩ := shorten D (fun _ => True)
  obtain ⟨h,high⟩ := shorten D Valid
  obtain ⟨k,ones⟩ := shorten D (fun v => ∃ j, v = List.replicate j true)
  refine ⟨l+h+k,?_⟩
  intro u hu W
  obtain ⟨x,m⟩ := minimal_word wf hu W
  have safe := exclusion D ok hu m
  obtain ⟨a,b,j,ge,e⟩ := m.2.1
  have last := bits_last m.1
  rw [e] at last safe
  obtain ⟨a',_,la,ha⟩ := low a trivial
  obtain ⟨b',hb',lb,hb⟩ := high b (valid_tail last)
  obtain ⟨_,⟨n,rfl⟩,ln,hr⟩ := ones (List.replicate (j-W) true) ⟨_,rfl⟩
  rw [List.length_replicate] at ln
  have same := link_substitution D ha hb (u:=u) rfl hr W
  rw [Nat.add_sub_of_le ge] at same
  exact ⟨a',b',W+n,by omega,by omega,by omega,by omega,hb',exclusion_of_link D safe same⟩

/-- The bound is uniform in the guard u as well as the target W.
Minimality need not survive shortening. Exclusion does. -/
theorem bounded_exclusion {R : Rel}
    (ok : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y))
    (wf : WellFounded (Edge R)) :
    ∃ n : Nat, ∀ u : List Bool, u.getLast? = some true → ∀ W : Nat,
      ∃ (a b : List Bool) (j x : Nat), a.length ≤ n ∧ b.length ≤ n ∧
        W ≤ j ∧ j ≤ W+n ∧ 0 < x ∧ bits x = a ++ block u j ++ b ∧
        (∀ y, 0 < y → Padded u q (width x) (bits y) → ¬R x y) := by
  obtain ⟨n,bound⟩ := bounded_word D ok wf
  refine ⟨n,?_⟩
  intro u hu W
  obtain ⟨a,b,j,la,lb,lo,hi,hb,safe⟩ := bound u hu W
  obtain ⟨x,hx,e⟩ := of_bits _ (canonical hu hb a j)
  exact ⟨a,b,j,x,la,lb,lo,hi,hx,e,no_lower D ok hx (by rwa [e])⟩

private def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => [] :: ((words n).map (false :: ·) ++ (words n).map (true :: ·))

private theorem mem_words {v : List Bool} {n : Nat} (h : v.length ≤ n) :
    v ∈ words n := by
  induction n generalizing v with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : v.length = 0)]
    exact List.mem_cons_self
  | succ n ih =>
    rw [words]
    cases v with
    | nil => exact List.mem_cons_self
    | cons c v =>
      rw [List.length_cons] at h
      refine List.mem_cons.mpr (Or.inr (List.mem_append.mpr ?_))
      cases c
      · exact Or.inl (List.mem_map.mpr ⟨v,ih (by omega),rfl⟩)
      · exact Or.inr (List.mem_map.mpr ⟨v,ih (by omega),rfl⟩)

private theorem split_member {v : List Bool} {l : List (List Bool)} (h : v ∈ l) :
    ∃ a b, l.flatten = a ++ v ++ b := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · exact ⟨[],l.flatten,rfl⟩
    obtain ⟨a,b,e⟩ := ih tail
    exact ⟨x ++ a,b,by simp only [List.flatten_cons,e,List.append_assoc]⟩

/-- A single canonical guard whose relation is realized around every
possible middle. Concatenate all short words, then add a leading one.
Replacing the occurrence of a representative by its equivalent middle
changes no state relation. The untouched part supplies both corrections. -/
theorem universal_guard :
    ∃ u : List Bool, u.getLast? = some true ∧ ∀ v : List Bool, ∃ a b : List Bool,
      a.length + b.length ≤ u.length ∧ b.getLast? = some true ∧
      Link D (a ++ v ++ b) = Link D u := by
  obtain ⟨n,short⟩ := shorten D (fun _ => True)
  refine ⟨(words n).flatten ++ [true],by rw [List.getLast?_append]; rfl,?_⟩
  intro v
  obtain ⟨z,_,le,hz⟩ := short v trivial
  obtain ⟨a,b,e⟩ := split_member (mem_words le)
  refine ⟨a,b ++ [true],?_,by rw [List.getLast?_append]; rfl,?_⟩
  · rw [e]
    simp only [List.length_append]
    omega
  rw [e, List.append_assoc (a ++ z)]
  funext s t
  simp only [link_append,hz]

/-- In particular this guard generates a minimal two-sided ideal.
Every extension w ++ v can be wrapped back to w. -/
theorem minimal_ideal :
    ∃ w : List Bool, w.getLast? = some true ∧ ∀ v : List Bool, ∃ a b : List Bool,
      a.length + b.length ≤ w.length ∧ b.getLast? = some true ∧
      Link D (a ++ (w ++ v) ++ b) = Link D w := by
  obtain ⟨w,h,wrap⟩ := universal_guard D
  exact ⟨w,h,fun v => wrap (w ++ v)⟩

/-- Arbitrary middle words can be supplied with at most C extra bits
to realize this relation, always with a one at the high end. -/
def Wraps (C : Nat) (w : List Bool) : Prop :=
  ∀ v : List Bool, ∃ a b : List Bool,
    a.length + b.length ≤ C ∧ b.getLast? = some true ∧ Link D (a ++ v ++ b) = Link D w

/-- For the same guard at every target width, the low and high flank
classes each admit bounded corrections. The choices are independent.
Once chosen, all canonical seeds with those flank relations have the
same forbidden padded pattern. -/
theorem guarded_flanks {R : Rel}
    (ok : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y))
    (wf : WellFounded (Edge R)) :
    ∃ u : List Bool, u.getLast? = some true ∧ ∃ C : Nat, ∀ W : Nat,
      ∃ (j : Nat) (L H : List Bool), W ≤ j ∧ j ≤ W+C ∧
        Wraps D C L ∧ Wraps D C H ∧
        ∀ l h : List Bool, Link D l = Link D L → Link D h = Link D H →
          ∀ x, 0 < x → bits x = l ++ List.replicate j true ++ h →
            ∀ y, 0 < y → Padded u q (width x) (bits y) → ¬R x y := by
  obtain ⟨u,hu,wrap⟩ := universal_guard D
  obtain ⟨n,bound⟩ := bounded_word D ok wf
  refine ⟨u,hu,n+u.length,?_⟩
  intro W
  obtain ⟨a,b,j,la,lb,lo,hi,hb,safe⟩ := bound u hu W
  refine ⟨j,a ++ u,u ++ b,lo,by omega,?_,?_,?_⟩
  · intro v
    obtain ⟨p,s,len,last,e⟩ := wrap v
    refine ⟨a ++ p,s,by rw [List.length_append]; omega,last,?_⟩
    rw [List.append_assoc a,List.append_assoc a]
    funext i k
    rw [link_append,link_append _ a u,e]
  · intro v
    obtain ⟨p,s,len,last,e⟩ := wrap v
    refine ⟨p,s ++ b,by rw [List.length_append]; omega,?_,?_⟩
    · rcases hb with rfl | hb
      · rwa [List.append_nil]
      rw [List.getLast?_append,hb]
      rfl
    rw [← List.append_assoc]
    funext i k
    rw [link_append,link_append _ u b,e]
  intro l h el eh x hx ex
  apply no_lower D ok hx
  apply exclusion_of_link D safe
  rw [ex,show a ++ block u j ++ b = (a ++ u) ++ List.replicate j true ++ (u ++ b) by
    simp only [block,List.append_assoc]]
  funext i k
  simp only [link_append,el,eh]

/-- A pattern in the padding supplies both the cutoff and the rejected
comparison. Shift to the last earlier drop. There is no restriction on
the size of T relative to the input width or the lift length. -/
theorem window {R : Rel} {F : Nat → Nat} (tr : Trans R) (unit : UnitChange F)
    {x B a T : Nat} {u : List Bool} (start : 0 < a) (le : a ≤ T)
    (big : width B + a ≤ width x)
    (exclude : ∀ y, 0 < y → Padded u q (width x) (bits y) → ¬R x y)
    (marker : ∀ t, a ≤ t → t ≤ T → Padded u q (width x) (bits (Nat.repeat F t x))) :
    ∃ i, i < a ∧
      let z := Nat.repeat F i x
      width x ≤ width z + i ∧ width z ≤ width x + i ∧
      (∀ t, t ≤ T-i → B < Nat.repeat F t z) ∧
      (∀ d, 0 < d → d ≤ T-i → ¬R z (Nat.repeat F d z)) := by
  let f := fun t => Nat.repeat F t x
  have safe (j : Nat) (hj : j ≤ T) : B < f j := by
    have wide : width B < width (f j) := by
      by_cases early : j < a
      · have lo : width x ≤ width (f j) + j := width_floor unit x j
        omega
      obtain ⟨v,w,e,lv⟩ := marker j (by omega) hj
      unfold f
      rw [← bits_length (Nat.repeat F j x),e,List.length_append,List.length_append]
      omega
    exact Nat.lt_of_not_ge (fun h => Nat.not_le_of_lt wide (width_mono h))
  obtain ⟨i,hi,drop,last⟩ := last_before (fun j => R x (f j)) (a-1)
  refine ⟨i,by omega,width_floor unit x i,width_ceiling unit x i,?_,?_⟩
  · intro t ht
    rw [← repeat_add]
    exact safe _ (by omega)
  intro d hd cap below
  rw [← repeat_add] at below
  have pos (j : Nat) (hj : j ≤ T) : 0 < f j :=
    Nat.lt_of_le_of_lt (Nat.zero_le B) (safe j hj)
  have reject : R x (f (i+d)) := by
    rcases drop with rfl | less
    · exact below
    exact tr _ _ _ (pos 0 (by omega)) (pos i (by omega)) (pos (i+d) (by omega)) less below
  by_cases early : i+d < a
  · exact last _ (by omega) (by omega) reject
  exact exclude _ (pos (i+d) (by omega)) (marker _ (by omega) (by omega)) reject

end SmallMachineRank.Low.Guard
