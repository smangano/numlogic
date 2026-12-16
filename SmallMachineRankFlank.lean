import SmallMachineRankMarker

/-!
# A protected block of ones with bounded flanks

A minimal positive word containing W consecutive ones forbids every
lower word with q consecutive ones after that word has ended. Indeed
the second run could be lengthened until it too had W ones.

The minimal word may have arbitrary digits on either side of the
marked block. Replace each flank by a bounded representative with
exactly the same relation between incoming and outgoing comparator
states when the other track is allowed any digits. Shortening loses
minimality but preserves the exclusion of lower words.
-/
namespace SmallMachineRank.Low
open SmallMachineRegular SmallMachineU.EnvelopeLower

variable {q : Nat} (D : DFA Bool q)

/-- An empty high flank leaves the last one of the marked block
at the leading end. A nonempty high flank must supply its own one. -/
private def Valid (b : List Bool) : Prop :=
  b = [] ∨ b.getLast? = some true

private theorem valid_tail {a b : List Bool} (h : (a ++ b).getLast? = some true) :
    Valid b := by
  rw [List.getLast?_append] at h
  cases hb : b.getLast? with
  | none => exact Or.inl (List.getLast?_eq_none_iff.mp hb)
  | some z =>
    rw [hb] at h
    exact Or.inr (hb.trans h)

private theorem canonical {a b : List Bool} {n : Nat} (hn : 0 < n) (hb : Valid b) :
    (a ++ List.replicate n true ++ b).getLast? = some true := by
  rcases hb with rfl | last
  · rw [List.append_nil,List.getLast?_append,List.getLast?_replicate,if_neg (by omega)]
    rfl
  rw [List.getLast?_append,last]
  rfl

/-- No accepted response containing q ones entirely against padding. -/
private def Safe (u : List Bool) : Prop :=
  ∀ a b : List Bool, Valid b → u.length ≤ a.length →
    ¬D.final (scan D D.init u (a ++ List.replicate q true ++ b))

private theorem lengthen {u a b : List Bool} (le : u.length ≤ a.length)
    (acc : D.final (scan D D.init u (a ++ List.replicate q true ++ b))) (W : Nat) :
    ∃ v : List Bool, D.final (scan D D.init u (v ++ List.replicate W true ++ b)) := by
  let f := fun i => scan D D.init u (a ++ List.replicate i true)
  let g := fun s => D.step s none (some true)
  have len (i) : u.length ≤ (a ++ List.replicate i true).length := by
    rw [List.length_append]; omega
  have step (i : Nat) : f (i+1) = g (f i) := by
    unfold f g
    rw [List.replicate_succ',← List.append_assoc,scan_after_shorter _ _ _ _ _ (len i)]
    rfl
  obtain ⟨j,_,ge,e⟩ := unary_many f g step W
  have split (n m : Nat) :
      List.replicate (n+m) true = List.replicate n true ++ List.replicate m true := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc,List.replicate_succ',ih,List.replicate_succ',List.append_assoc]
  refine ⟨a ++ List.replicate (j-W) true,?_⟩
  rw [List.append_assoc a,← split,Nat.sub_add_cancel ge,
      scan_after_shorter _ _ _ _ _ (len j),show scan D D.init u _ = _ from e,
      ← scan_after_shorter _ _ _ _ _ (len q)]
  exact acc

private theorem safe_word {R : Rel}
    (ok : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y))
    (wf : WellFounded (Edge R)) {W : Nat} (hw : 0 < W) :
    ∃ a b : List Bool, Valid b ∧ Safe D (a ++ List.replicate W true ++ b) := by
  apply Classical.byContradiction
  intro none
  have impossible (x : Nat) : 0 < x → ∀ a b : List Bool,
      bits x = a ++ List.replicate W true ++ b → False := by
    induction x using wf.induction with
    | h x ih =>
      intro hx a b e
      have last := bits_last hx
      rw [e] at last
      apply none
      refine ⟨a,b,valid_tail last,?_⟩
      rw [← e]
      intro v z hz le acc
      obtain ⟨u,lower⟩ := lengthen D le acc W
      obtain ⟨y,hy,ey⟩ := of_bits _ (canonical (a:=u) hw hz)
      have accepted : D.Accepts (bits x) y := by
        unfold DFA.Accepts
        rwa [ey]
      exact ih y ⟨hx,hy,(ok _ _ hx hy).mp accepted⟩ hy u z ey
  obtain ⟨x,hx,ex⟩ := of_bits _ (canonical (a:=[]) (b:=[]) hw (Or.inl rfl))
  exact impossible x hx [] [] ex


/-- Only finitely many answer patterns exist for a fixed list of
yes/no tests. Each realized pattern has a bounded representative. -/
private theorem representatives {ι : Type}
    (test : ι → List Bool → Prop) (tests : List ι) (good : List Bool → Prop) :
    ∃ n : Nat, ∀ u, good u → ∃ v, good v ∧ v.length ≤ n ∧
      ∀ i ∈ tests, test i u ↔ test i v := by
  induction tests generalizing good with
  | nil =>
    by_cases h : ∃ v, good v
    · obtain ⟨v,hv⟩ := h
      exact ⟨v.length,fun _ _ => ⟨v,hv,Nat.le_refl _,by simp⟩⟩
    exact ⟨0,fun u hu => False.elim (h ⟨u,hu⟩)⟩
  | cons i r ih =>
    obtain ⟨n,yes⟩ := ih (fun u => good u ∧ test i u)
    obtain ⟨m,no⟩ := ih (fun u => good u ∧ ¬test i u)
    refine ⟨n+m,?_⟩
    intro u hu
    by_cases h : test i u
    · obtain ⟨v,⟨hv,h'⟩,le,same⟩ := yes u ⟨hu,h⟩
      refine ⟨v,hv,by omega,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | t
      · exact iff_of_true h h'
      exact same _ t
    obtain ⟨v,⟨hv,h'⟩,le,same⟩ := no u ⟨hu,h⟩
    refine ⟨v,hv,by omega,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | t
    · exact iff_of_false h h'
    exact same _ t

private def Link (u : List Bool) (s t : Fin q) : Prop :=
  ∃ v : List Bool, u.length = v.length ∧ scan D s u v = t

private theorem shorten (good : List Bool → Prop) :
    ∃ n : Nat, ∀ u, good u → ∃ v, good v ∧ v.length ≤ n ∧ Link D u = Link D v := by
  let pairs := (List.finRange q).flatMap fun s => (List.finRange q).map fun t => (s,t)
  obtain ⟨n,small⟩ := representatives (fun p u => Link D u p.1 p.2) pairs good
  refine ⟨n,?_⟩
  intro u hu
  obtain ⟨v,hv,le,same⟩ := small u hu
  refine ⟨v,hv,le,?_⟩
  funext s t
  apply propext
  exact same (s,t) (List.mem_flatMap.mpr ⟨s,List.mem_finRange _,
    List.mem_map.mpr ⟨t,List.mem_finRange _,rfl⟩⟩)

private theorem link_append (u w : List Bool) (s t : Fin q) :
    Link D (u ++ w) s t ↔ ∃ z, Link D u s z ∧ Link D w z t := by
  constructor
  · rintro ⟨v,e,h⟩
    rw [List.length_append] at e
    have l : u.length = (v.take u.length).length := by rw [List.length_take]; omega
    refine ⟨_,⟨_,l,rfl⟩,v.drop u.length,by rw [List.length_drop]; omega,?_⟩
    rw [← scan_append _ _ _ _ _ _ l,List.take_append_drop]
    exact h
  rintro ⟨z,⟨a,la,rfl⟩,b,lb,h⟩
  exact ⟨a++b,by rw [List.length_append,List.length_append,la,lb],
    by rw [scan_append _ _ _ _ _ _ la,h]⟩

private theorem safe_of_link {u w : List Bool} (safe : Safe D u)
    (same : Link D u = Link D w) : Safe D w := by
  intro a b valid le acc
  have len : w.length = (a.take w.length).length := by rw [List.length_take]; omega
  have reach : Link D u D.init (scan D D.init w (a.take w.length)) := by
    rw [same]
    exact ⟨_,len,rfl⟩
  obtain ⟨v,lv,eq⟩ := reach
  apply safe (v ++ a.drop w.length) b valid (by rw [List.length_append]; omega)
  rw [List.append_assoc v,List.append_assoc v,scan_after_shorter _ _ _ _ _ (Nat.le_of_eq lv),eq,
      ← scan_after_shorter _ _ _ _ _ (Nat.le_of_eq len),← List.append_assoc,← List.append_assoc,
      List.take_append_drop]
  exact acc


private theorem bounded_safe {R : Rel}
    (ok : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y))
    (wf : WellFounded (Edge R)) :
    ∃ n : Nat, ∀ W : Nat, 0 < W → ∃ a b : List Bool, Valid b ∧ a.length ≤ n ∧ b.length ≤ n ∧
      Safe D (a ++ List.replicate W true ++ b) := by
  obtain ⟨m,low⟩ := shorten D (fun _ => True)
  obtain ⟨n,high⟩ := shorten D Valid
  refine ⟨m+n,?_⟩
  intro W hw
  obtain ⟨a,b,hb,avoid⟩ := safe_word D ok wf hw
  obtain ⟨u,_,lu,hu⟩ := low a trivial
  obtain ⟨v,hv,lv,h⟩ := high b hb
  refine ⟨u,v,hv,by omega,by omega,safe_of_link D avoid ?_⟩
  funext s t
  simp only [link_append,hu,h]

/-- Numeric value of an arbitrary low-end-first bit string, possibly
empty or padded at its high end. -/
private def value : List Bool → Nat
  | [] => 0
  | b::w => 2 * value w + b.toNat

private theorem value_bound (u : List Bool) : value u < 2^u.length := by
  induction u with
  | nil => decide
  | cons b u ih =>
    rw [value,List.length_cons,Nat.pow_succ]
    cases b <;> simp [Bool.toNat] <;> omega

private theorem value_bits (x : Nat) : value (bits x) = x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases zero : x = 0
    · subst x; decide +kernel
    have shape : bits x = x.testBit 0 :: bits (x/2) := by
      unfold bits
      rw [width,if_neg zero,List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext i
      exact Nat.testBit_succ _ _
    rw [shape,value,ih _ (by omega),Nat.testBit_zero]
    by_cases odd : x % 2 = 1
    · rw [decide_eq_true odd]; simp [Bool.toNat]; omega
    rw [decide_eq_false odd]; simp [Bool.toNat]; omega

private theorem value_append (u v : List Bool) :
    value (u ++ v) = value u + 2^u.length * value v := by
  induction u with
  | nil => simp [value]
  | cons b u ih =>
    rw [List.cons_append,value,ih,value,List.length_cons,Nat.pow_succ',Nat.mul_assoc]
    omega

private theorem value_ones (W : Nat) (v : List Bool) :
    value (List.replicate W true ++ v) + 1 = 2^W * (value v + 1) := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [List.replicate_succ,List.cons_append,value,Nat.pow_succ',Nat.mul_assoc,← ih]
    simp [Bool.toNat]
    <;> omega

private theorem marked_value (W : Nat) (a b : List Bool) :
    value (a ++ List.replicate W true ++ b) =
      (value b + 1) * 2^(W+a.length) - (2^a.length - value a) := by
  have := value_bound a
  have h := congrArg (fun z => 2^a.length * z) (value_ones W b)
  dsimp only at h
  rw [Nat.mul_add,Nat.mul_one] at h
  rw [List.append_assoc,value_append,Nat.add_comm W,Nat.pow_add,Nat.mul_comm (value b+1),
      Nat.mul_assoc,← h]
  omega


/-- The high coefficient, the low deficit and the extra width are
bounded by one constant independent of the desired run length. -/
theorem flanks {R : Rel}
    (ok : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y))
    (wf : WellFounded (Edge R)) :
    ∃ C : Nat, ∀ W : Nat, 0 < W → ∃ H V c : Nat, 0 < H ∧ H ≤ C ∧
      W ≤ V ∧ V ≤ W+C ∧ 0 < c ∧ c ≤ C ∧
      (∀ y, 0 < y → Mark q (H*2^V-c) y → ¬R (H*2^V-c) y) := by
  obtain ⟨n,short⟩ := bounded_safe D ok wf
  refine ⟨2^n,?_⟩
  intro W hw
  obtain ⟨a,b,hb,la,lb,safe⟩ := short W hw
  have := Nat.lt_two_pow_self (n:=n)
  have := Nat.pow_le_pow_right (by decide : 0 < 2) la
  have := Nat.pow_le_pow_right (by decide : 0 < 2) lb
  have := value_bound a
  have := value_bound b
  refine ⟨value b+1,W+a.length,2^a.length-value a,by omega,by omega,by omega,
    by omega,by omega,by omega,?_⟩
  obtain ⟨x,hx,e⟩ := of_bits _ (canonical (a:=a) hw hb)
  have num := marked_value W a b
  rw [← e,value_bits] at num
  rw [← num]
  rintro y hy ⟨p,s,shape,long⟩ less
  have acc := (ok x y hx hy).mpr less
  have last := bits_last hy
  rw [shape] at last
  rw [← e] at safe
  apply safe p s (valid_tail last) (by rw [bits_length]; exact long)
  unfold DFA.Accepts at acc
  rwa [shape] at acc

end SmallMachineRank.Low
